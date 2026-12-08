-- Intro to computer-assisted proof

-- Upper-bounded naturals

{-# OPTIONS --allow-unsolved-metas #-}

module Fin where

open import Bool
open import Nat
open import List renaming (_++_ to _++L_ ; reverse to reverseL)
open import PropositionalEquality
open import Logic


data Fin : ℕ → Set where
  zero : {n : ℕ} → Fin (suc n)
  suc : {n : ℕ} → Fin n → Fin (suc n)
  
ssz : Fin 4
ssz = suc (suc zero)
