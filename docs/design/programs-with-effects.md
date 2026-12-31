# How Certified Programs Should Do Input And Output

**Status:** accepted with the pull request that adds it, 2026-12-31. [ADR-39](../decisions/adr-39-programs-with-effects.md) records the decision. Nothing is built yet. The trial that it rests on is not public, so this page says what it showed.

**The question.** An extracted program reads all its input, computes one answer and stops. The [vision](../vision.md#open-questions) asks whether certified programs should also cover effects, which here means input, output and anything else that a program asks of the system it runs on.

**The recommendation:** yes, with no new language feature.

1. **Write the program as a state machine** that asks a question, hears an answer and moves on. A short loop outside Feijoa carries out the questions.
2. **Make every way that the system can answer part of the type,** failures and short writes included. The program then has to say what it does about each.
3. **Prove the part about input and output once,** in a library module that any program of the same shape uses.
4. **Keep the loop free of decisions.** Prove in Lean what it does with plain data, and test its calls to the system hard.

## The problem

Someone who wants a certified filter, server or command-line tool today gets a function, and writes the code around it. That code is where many faults have been found. [Fonseca et al.](../bibliography.md#fonseca-et-al-2017) tested three verified distributed systems. None of the sixteen faults was in the proved protocols, and eleven were in the unproved layer between the program and the operating system. In our sorting, five of the eleven were an answer from the system that nobody had planned for, such as a read that returned part of a message. Two more came from packing and unpacking data in that layer.

The same study bears on this design in three more ways:

- **The design would have missed four of the eleven:** a crash between two steps of saving, a lost packet, a message too large for a buffer, and a stack overflow.
- **Nine of the eleven made a server crash or hang.** All four of those are among them, and the theorems below do not say that a program replies.
- **The system that proved most of its layer, IronFleet, had no fault in it.** The study concludes that proofs about communication would have prevented half of the eleven. It is one system, and the study aimed its tests at the layer of another. [What others do](#what-others-do) says what we take from it.

[CoCon](../bibliography.md#popescu-lammich-and-hou-2020), a conference system with a proved core, had a data race in its unproved web layer that mixed up two users' tokens. The fix took 3.5 days, partly because its developers trusted the proof too far to believe the report.

## The design

A machine has a type of states and two functions:

```text
asks : State -> Sum Result Question       stop with a result, or ask a question
next : State -> Answer -> State           hear the answer and move to a new state
```

For standard input and output there are two questions, "read some input" and "write these bytes", and a result is an exit code. An answer is the bytes that came, the number of bytes written, or a failure.

**What the system may do is a definition,** `os`, that says which answers may follow a question:

- A read returns any beginning of the input that is left, and returns nothing only at its end.
- A write takes any number of the bytes given.
- Either may fail at any time, and a failed write may have written some of its bytes.

**The library module covers every program that reads bytes one after another.** Such a program is a step function, a function that says what to write, and a first state. The right output for an input is what these give on the whole of it. For every sequence of answers that `os` allows, the module proves:

- At every moment, the output is a beginning of the right output.
- If the program ends with exit code 0, it has read all its input and written all its output.
- When the program asks for more input, it owes no output for the input so far.
- For every input, some run ends with exit code 0. Without this, a program that always gives up would pass.

The author adds one theorem: that the right output is what the user wanted, said without the program's own functions.

**Three things about the loop are proved in Lean,** and come with it. It asks and hears in the order that the machine says. The bytes that go out are the numbers that the program wrote. And an empty read or exit code 0 never comes from the loop's own handling of sizes and codes.

**What stays trusted:**

- that the real system gives only the answers that `os` allows, and that the code which carries out a question reports them truly
- that the machine in the extracted Lean program is the machine of the Feijoa theorem
- the printer of the Lean code and Lean's compiler, as for [every native program](native-tcb.md)

**What the design does not promise:** that a program replies in time or at all, that it survives being killed, or anything about what its output means to whoever reads it.

## The trial

We built two programs this way on Feijoa at `5858ddf`, without changing Feijoa. One sends back, for each line, the line before it. The other is a gate in front of an AI agent's tools: it passes on a line if a policy allows it, and otherwise writes "refused". An agent who had not seen the design being made wrote the gate.

- **Both are proved and run.** They gave the right output on 450 random inputs, many of them hostile, cut into reads of 1 to 65,536 bytes.
- **The general proof was written once,** in about 270 lines of code. The gate's author made it from the first program's proof by putting variables in place of that program's functions, and changed no step. The gate and its policy take 49 lines, and the proof about them 135, without the imports.
- **Seven planted faults were all rejected,** such as a short write taken for a whole one, or `..` let through in a path. We chose them, so this shows that the theorems say something, not how many faults they would catch.
- **Memory follows the longest line.** The bytes of a read are held as a list of numbers, so one line of 8 million bytes took the first program about 375 MB. The gate limits a line to 200 bytes.
- **The time grows in step with the input.** The first program took 2.0 seconds for 8 million bytes with one byte for each read, and 0.9 with 4,096. A Python program that reads and answers a line at a time took 0.26. Both took about a tenth of that for a tenth of the input. These are the middle of three runs on a shared cloud machine.

**Five faults were outside the proof,** in the loop and in `os`, 35 lines together:

| Fault | What happened | Repair |
| --- | --- | --- |
| The loop asked for 65,536 bytes at a time | Lean's `IO.FS.Stream.read` waits for that many or the end, so a client that sends a line and waits got no reply | Ask for one byte. The proofs hold for any cutting |
| `os` said that a failed write writes nothing | 40,000 bytes sent to a file with room for 1,024 filled it, and then the write failed | Allow it in `os` |
| The loop accepted a read size of 0 | An empty read looked like the end of the input, and the program ended with exit code 0 and no output | Limit the size |
| The loop cut each number down to a byte | A program that writes 300 wrote 44 and ended with exit code 0 | Report a failed write |
| The system keeps eight bits of an exit code | A program that ends with 256 seemed to end with 0 | Turn 255 and above into 255 |

Each author of a loop would have to find these again. That is the main reason for Feijoa to supply one.

**Lean proofs now exclude the last three,** in under thirty lines, and the repaired loop runs with the functions that they are about. That leaves 11 of its 21 lines unproved, the ones that call the system. No such proof would have found the first two faults, which are about how the real system behaves.

**A theorem can repeat a mistake of the program.** The gate's policy was first stated with the function that the gate runs. A version that let `..` through was then accepted. This leads to the rule for authors above.

## What others do

| System | How a program with effects is described | What stays unproved |
| --- | --- | --- |
| [Hancock and Setzer](../bibliography.md#hancock-and-setzer-2000) | A possibly infinite tree of questions. The type of an answer may depend on the question | Running the tree |
| [Koh et al.](../bibliography.md#koh-et-al-2019) and [Zhang et al.](../bibliography.md#zhang-et-al-2021), in Rocq | Interaction trees, which develop that idea, and a server in C proved to follow one | The model of the sockets, matched partly by hand to a verified operating system |
| [IronFleet](../bibliography.md#hawblitzel-et-al-2015), in Dafny | A state machine for each host, and a log of every send and receive. Replies are proved too, if the network and the hosts keep going | A short main loop, the description of the network calls, and the compilers |
| [CakeML](../bibliography.md#férée-et-al-2018) | Calls to a model of the file system, in which writes may be short | The C code behind each call, kept short |
| [F\*](../bibliography.md#andrici-et-al-2024) | Effects are part of the language's types | The step to OCaml, and what runs the OCaml |
| [Rattle](../bibliography.md#rattle-2026) | A contract on the log of system calls: one part holds after every call, another on return | The step from source text to its intermediate form, the machine, and the operating system |
| [A lightbulb controller](../bibliography.md#erbsen-et-al-2021), in Rocq | A predicate on the list of the processor's reads and writes to its devices. One theorem covers the program, the compiler and the processor | The tools that turn the processor's design into a chip, and the network card. Timing is left out |
| [Moon and Varshney](../bibliography.md#moon-and-varshney-2026), in Dafny | An AI model gives arbitrary answers, and the program around it keeps to a policy | The outside functions, and that every effect goes through them |
| [Sans-I/O](../bibliography.md#sans-io), in ordinary software | A protocol takes bytes and returns bytes, and never touches a socket | Everything. It is a way to test |

**We adopt** the separation that Sans-I/O recommends and that CoCon's core has, CakeML's short writes, and Rattle's pair of theorems, one for every moment and one for the exit. Zhang et al. found by testing that some clients of their proved server could hang, so testing with a client that waits belongs to the design.

**From IronFleet we adopt proofs about the layer itself.** Its authors proved the code that turns messages into bytes and back. They still trust a short main loop, which calls the proved step again and again, and a description of the network calls. This design ends in the same place, with `os` as the description. It differs in one way: IronFleet proves replies, under assumptions about the network and the hosts, and we do not.

**We depart from interaction trees** in two ways. The answers have one type for all questions, so a program must also handle an answer of the wrong kind. And two programs are compared by what they show after each list of answers, `List Answer -> Sum Result Question`, which needs no infinite trees. These functions are the final machine, a standard fact ([Goy](../bibliography.md#goy-2018), Proposition 10). In the trial, Feijoa proved it in about forty lines, and that machines which a relation keeps in step have equal behaviours. Neither program needed this, so it stays out of the library until one does.

## Alternatives

- **Do nothing.** Authors go on writing their own loop around a pure function. It costs Feijoa nothing, and each of them meets the five faults above without a type that names them. It would be the right choice if few users want whole programs.
- **Interaction trees in the library.** They can be built without a new rule ([Ahrens, Capriotti and Spadotti](../bibliography.md#ahrens-capriotti-and-spadotti-2015)), and [Agda's cubical library](../bibliography.md#agdas-interaction-trees) has them. They handle answers whose type depends on the question. Nobody has tried them in Feijoa. The extractor exports only plain data, which a machine's state can be and an infinite tree cannot. So a machine would be needed to run one.
- **Effects in the language's types,** as in F\*. This changes the rules, the model and every theorem about them, and a loop still has to carry the effects out.
- **An abstract type `IO` that the extractor maps to Lean's,** which is how Lean itself does input and output. Programs would look familiar. But nothing could be proved about what they do until somebody described what each `IO` action may answer, and that description is `os` again.
- **Proofs that reach the machine's system calls,** as in Rattle, CakeML and the lightbulb controller. The last has no unproved loop, and took its authors about four person-years. Feijoa's proofs [stop at an intermediate program](native-tcb.md), so the compiler would have to come first.

## Steps

1. **The library module, with the two programs as examples** in `examples/`. Today's extractor is enough, because the loop, with its Lean proofs, can stand in for the `main` that it writes. The step brings the trial's files here, so that anybody can repeat the results above.
2. **A second shape of program,** such as one that opens files or serves two clients. It decides whether the loop and the questions are general enough. The gate already wants two more questions: a second output, so that refusals and actions do not share one stream, and the arguments of the command line.
3. **The loop as an option of `feijoa extract`,** if step 2 leaves it short. It changes what a generated file guarantees, so it needs its own change to the [extraction specification](extraction.md).

Each question that the loop can carry out comes with its line in `os`, and with a test that pushes the real system into each answer: short reads, a full disk, a closed pipe, a client that waits.

**Rules for authors,** for the guide when step 1 lands: state what is right without the program's own functions. Break each function, and see the proof fail. Extract the machine that the theorem names. Tell whoever reads the output to ignore a last line without a newline, since a failed write can leave half a line behind.

## Costs

- **More unproved code that Feijoa answers for:** the 11 lines that call the system, and more with each question.
- **A description of the system that can be wrong.** Ours was, once in 18 lines.
- **Readers may take "certified" for a promise about the whole program.** Every example has to say what its theorem covers. A gate that lets `/work/a` through does not know whether that is a link to somewhere else.

## What is open

- **Size.** The programs have 9 and 49 lines, and both work line by line.
- **Crashes, time and many clients.** A killed program gives no answer, and neither does a message that never comes. If the loop decides which client sent what, it makes the kind of decision that failed in CoCon.
- **Short writes in a real run.** Lean's `write` does not say how many bytes went out, so the loop reports all or a failure. No test has reached a short write.
- **Other systems than Linux.**
- **What would undo the design:** a loop that has to make decisions, authors who find a loop of their own as easy, or a real program that needs answers whose type depends on the question.

We searched with a general search engine on 2026-12-31 and did not search a citation index.
