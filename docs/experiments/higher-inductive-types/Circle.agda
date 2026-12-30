{-# OPTIONS --cubical #-}
module Circle where
open import Base

-- Accepted: coercion along a constant line fixes the loop of a circle declared as its own type.
data S1 : Set where
  base : S1
  loop : base ≡ base

lp : _≡_ {A = base ≡ base} (λ j → transp (λ i → S1) i0 (loop j)) loop
lp = refl
