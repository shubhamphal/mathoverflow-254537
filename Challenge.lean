module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Topology.Instances.Matrix

namespace Mathoverflow254537

@[expose] public section

abbrev Unitary (n : ℕ) := ↥(Matrix.unitaryGroup (Fin n) ℂ)

noncomputable def standardRepresentation (n : ℕ) :
    Representation ℂ (Unitary n) (Fin n → ℂ) :=
  (Units.coeHom (Module.End ℂ (Fin n → ℂ))).comp
    (Matrix.UnitaryGroup.embeddingGL (n := Fin n) (α := ℂ))

def dimensionCriterion (a b c : ℕ) : Prop :=
  a ^ 2 + b ^ 2 + c ^ 2 + (Nat.gcd (Nat.gcd a b) c) ^ 2 ≤
    a * b * c + (Nat.gcd a b) ^ 2 + (Nat.gcd a c) ^ 2 + (Nat.gcd b c) ^ 2

def unsquaredDimensionCriterion (a b c : ℕ) : Prop :=
  a ^ 2 + b ^ 2 + c ^ 2 + Nat.gcd (Nat.gcd a b) c ≤
    a * b * c + Nat.gcd a b + Nat.gcd a c + Nat.gcd b c

def Realizable (a b c : ℕ) : Prop :=
  ∃ H : Subgroup (Unitary a × Unitary b × Unitary c),
    IsClosed (H : Set (Unitary a × Unitary b × Unitary c)) ∧
    let left : H →* Unitary a := (MonoidHom.fst _ _).comp H.subtype
    let right : H →* (Unitary b × Unitary c) := (MonoidHom.snd _ _).comp H.subtype
    let ρa := (standardRepresentation a).comp left
    let ρb := (standardRepresentation b).comp ((MonoidHom.fst _ _).comp right)
    let ρc := (standardRepresentation c).comp ((MonoidHom.snd _ _).comp right)
    Representation.IsIrreducible ρa ∧ Representation.IsIrreducible ρb ∧
      Representation.IsIrreducible ρc ∧
      ∃ v, v ≠ 0 ∧ ∀ h : H,
        Representation.tprod (Representation.tprod ρa ρb) ρc h v = v

theorem not_realizable_codim_two (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ H : Subgroup (Unitary n × Unitary n × Unitary (n ^ 2 - 2)),
      let left : H →* Unitary n := (MonoidHom.fst _ _).comp H.subtype
      let right : H →* (Unitary n × Unitary (n ^ 2 - 2)) := (MonoidHom.snd _ _).comp H.subtype
      let ρa := (standardRepresentation n).comp left
      let ρb := (standardRepresentation n).comp ((MonoidHom.fst _ _).comp right)
      let ρc := (standardRepresentation (n ^ 2 - 2)).comp ((MonoidHom.snd _ _).comp right)
      Representation.IsIrreducible ρa ∧ Representation.IsIrreducible ρb ∧
        Representation.IsIrreducible ρc ∧
        ∃ v, v ≠ 0 ∧ ∀ h : H,
          Representation.tprod (Representation.tprod ρa ρb) ρc h v = v :=
  sorry

theorem realizable_two_two_two : Realizable 2 2 2 :=
  sorry

theorem realizable_codim_zero (n : ℕ) (hn : 1 ≤ n) : Realizable n n (n ^ 2) :=
  sorry

theorem realizable_codim_one (n : ℕ) (hn : 2 ≤ n) : Realizable n n (n ^ 2 - 1) :=
  sorry

theorem realizable_three_three_iff (c : ℕ) (hc1 : 1 ≤ c) (hc9 : c ≤ 9) :
    Realizable 3 3 c ↔ c ≠ 7 :=
  sorry

theorem mathoverflow_254537 :
    ¬ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      dimensionCriterion a b c →
      ∃ H : Subgroup (Unitary a × Unitary b × Unitary c),
        IsClosed (H : Set (Unitary a × Unitary b × Unitary c)) ∧
        let left : H →* Unitary a := (MonoidHom.fst _ _).comp H.subtype
        let right : H →* (Unitary b × Unitary c) := (MonoidHom.snd _ _).comp H.subtype
        let ρa := (standardRepresentation a).comp left
        let ρb := (standardRepresentation b).comp ((MonoidHom.fst _ _).comp right)
        let ρc := (standardRepresentation c).comp ((MonoidHom.snd _ _).comp right)
        Representation.IsIrreducible ρa ∧ Representation.IsIrreducible ρb ∧
          Representation.IsIrreducible ρc ∧
          ∃ v, v ≠ 0 ∧ ∀ h : H,
            Representation.tprod (Representation.tprod ρa ρb) ρc h v = v :=
  sorry

theorem mathoverflow_254537_unsquared :
    ¬ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      unsquaredDimensionCriterion a b c → Realizable a b c :=
  sorry

end

end Mathoverflow254537
