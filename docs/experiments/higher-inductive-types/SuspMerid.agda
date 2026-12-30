{-# OPTIONS --cubical #-}
module SuspMerid where
open import Base

-- Refused: coercion does not take a meridian of a declared suspension to the meridian exactly.
mer : (A : I → Set) (a : A i0) →
  _≡_ {A = north ≡ south} (λ j → transp (λ i → Susp (A i)) i0 (merid a j)) (merid (transp A i0 a))
mer A a = refl
