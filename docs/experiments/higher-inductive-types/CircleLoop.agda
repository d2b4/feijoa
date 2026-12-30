{-# OPTIONS --cubical #-}
module CircleLoop where
open import Base

-- Refused: it does not fix the loop exactly when the circle is a graph quotient.
S : Set
S = GQ ⊤ ⊤ (λ x → x) (λ x → x)

lp : _≡_ {A = _≡_ {A = S} (pt tt) (pt tt)} (λ j → transp (λ i → S) i0 (cell tt j)) (cell tt)
lp = refl
