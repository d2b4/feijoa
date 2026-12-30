{-# OPTIONS --cubical #-}
module GraphQuotient where
open import Base

-- Accepted: the circle, the suspension and the pushout, each defined as a graph quotient, have
-- eliminators that compute exactly on points and on paths, also into a type that varies.

data Bool : Set where false true : Bool
module _ {P E : Set} {s t : E → P} (C : GQ P E s t → Set)
  (p : (x : P) → C (pt x)) (c : (e : E) → PathP (λ i → C (cell e i)) (p (s e)) (p (t e))) where
  rec : (x : GQ P E s t) → C x
  rec (pt x) = p x
  rec (cell e i) = c e i
-- circle
S : Set
S = GQ ⊤ ⊤ (λ x → x) (λ x → x)
base : S
base = pt tt
loop : base ≡ base
loop = cell tt
module _ (C : S → Set) (b : C base) (l : PathP (λ i → C (loop i)) b b) where
  Srec : (x : S) → C x
  Srec = rec C (λ _ → b) (λ _ → l)
  sb : Srec base ≡ b
  sb = refl
  sl : _≡_ {A = PathP (λ i → C (loop i)) b b} (λ i → Srec (loop i)) l
  sl = refl
-- suspension
Sus : Set → Set
Sus A = GQ Bool A (λ _ → false) (λ _ → true)
module _ {A : Set} (C : Sus A → Set) (n : C (pt false)) (s : C (pt true))
  (m : (a : A) → PathP (λ i → C (cell a i)) n s) where
  pts : (b : Bool) → C (pt b)
  pts false = n
  pts true = s
  susrec : (x : Sus A) → C x
  susrec = rec C pts m
  sun : susrec (pt false) ≡ n
  sun = refl
  sus : susrec (pt true) ≡ s
  sus = refl
  sum : (a : A) → _≡_ {A = PathP (λ i → C (cell a i)) n s} (λ i → susrec (cell a i)) (m a)
  sum a = refl
-- pushout
module _ {A B D : Set} (f : D → A) (g : D → B) where
  PO : Set
  PO = GQ (A ⊎ B) D (λ d → inl (f d)) (λ d → inr (g d))
  module _ (C : PO → Set) (l : (a : A) → C (pt (inl a))) (r : (b : B) → C (pt (inr b)))
    (h : (d : D) → PathP (λ i → C (cell d i)) (l (f d)) (r (g d))) where
    pp : (x : A ⊎ B) → C (pt x)
    pp (inl a) = l a
    pp (inr b) = r b
    porec : (x : PO) → C x
    porec = rec C pp h
    pl : (a : A) → porec (pt (inl a)) ≡ l a
    pl a = refl
    pr : (b : B) → porec (pt (inr b)) ≡ r b
    pr b = refl
    pg : (d : D) → _≡_ {A = PathP (λ i → C (cell d i)) (l (f d)) (r (g d))} (λ i → porec (cell d i)) (h d)
    pg d = refl
