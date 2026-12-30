{-# OPTIONS --cubical #-}
module Base where

-- What the other files share. They need no library, only the primitives of Agda.
open import Agda.Primitive public
open import Agda.Primitive.Cubical public
  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_; primTransp to transp)
open import Agda.Builtin.Cubical.Path public
open import Agda.Builtin.Unit public
data Susp (A : Set) : Set where
  north south : Susp A
  merid : A → north ≡ south
refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} i = x
data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B
-- The quotient of a graph with points P and edges E.
data GQ (P E : Set) (s t : E → P) : Set where
  pt   : P → GQ P E s t
  cell : (e : E) → pt (s e) ≡ pt (t e)
