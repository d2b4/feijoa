{-# OPTIONS --cubical #-}
module SuspPole where
open import Base

-- Accepted: coercion takes a pole of a declared suspension to the pole.
pole : (A : I → Set) → transp (λ i → Susp (A i)) i0 north ≡ north
pole A = refl
