import TOD4_S1_ACTUAL_TEMPORAL_TERMINAL_TIMELIKE_PERTURBATION_R2
import TOD2_WEDGE_TEMPORAL_SUPREMUM_QUANTITATIVE_R3
import GEODESIC_FIELD_R3
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter Function MeasureTheory EMClassification.WedgeEdge
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- An actual smooth ordinary arc in the same written open widened
phase region. The endpoints and the derivative at the endpoints
are included; zero-length paths are added only at the word level. -/
structure ActualS1TemporalWrittenPiece (U : Set GeodesicState) where
  x : ℝ→SpaceTimeModel
  v : ℝ→SpaceTimeModel
  xc : Continuous x
  vc : Continuous v
  jet : ∀ t∈Icc (0:ℝ) 1,HasDerivAt x (v t) t
  phase : ∀ t∈Icc (0:ℝ) 1,(x t,v t)∈U

def ActualS1TemporalWrittenPiece.length {U : Set GeodesicState}
    (P : ActualS1TemporalWrittenPiece U) (ρ : GeodesicState→ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1,ρ (P.x t,P.v t)

/-- Genuine finite words in the actual widened chart. The length
tag is the sum of the same real auxiliary integrals of the pieces. -/
inductive ActualS1TemporalWrittenWord (U : Set GeodesicState) (ρ : GeodesicState→ℝ) :
    SpaceTimeModel→SpaceTimeModel→ℝ→Prop
  | nil (x : SpaceTimeModel) : ActualS1TemporalWrittenWord U ρ x x 0
  | push {a : SpaceTimeModel} {d : ℝ} (p : ActualS1TemporalWrittenPiece U) :
      ActualS1TemporalWrittenWord U ρ a (p.x 0) d→
      ActualS1TemporalWrittenWord U ρ a (p.x 1) (d+p.length ρ)

theorem ActualS1TemporalWrittenWord.trans
    {U : Set GeodesicState} {ρ : GeodesicState→ℝ} {a b c : SpaceTimeModel} {u v : ℝ}
    (A : ActualS1TemporalWrittenWord U ρ a b u)
    (B : ActualS1TemporalWrittenWord U ρ b c v) :
    ActualS1TemporalWrittenWord U ρ a c (u+v) := by
  induction B with
  | nil => simpa only [add_zero] using A
  | push p B IH =>
      rw [←add_assoc]
      exact ActualS1TemporalWrittenWord.push p IH

theorem ActualS1TemporalWrittenPiece.length_le_native_clock
    {U : Set GeodesicState} (p : ActualS1TemporalWrittenPiece U)
    (ρ : GeodesicState→ℝ) (Rc : Continuous ρ) (ℓ : SpaceTimeModel→L[ℝ]ℝ)
    (c : ℝ) (cmp : ∀ z∈U,c*ρ z≤ℓ z.2) :
    c*p.length ρ≤ℓ (p.x 1)-ℓ (p.x 0) := by
  let f : ℝ→ℝ := fun t=>ρ (p.x t,p.v t)
  let g : ℝ→ℝ := fun t=>ℓ (p.v t)
  have Fc : Continuous f := Rc.comp (p.xc.prodMk p.vc)
  have Gc : Continuous g := ℓ.continuous.comp p.vc
  have A := intervalIntegral.integral_mono_on (μ:=(volume : Measure ℝ)) (a:=(0:ℝ)) (b:=1) zero_le_one
    ((Fc.const_mul c).intervalIntegrable 0 1) (Gc.intervalIntegrable 0 1)
    (fun t T=>cmp (p.x t,p.v t) (p.phase t T))
  have D (t : ℝ) (T : t∈Icc (0:ℝ) 1) : HasDerivAt (ℓ∘p.x) (g t) t :=
    ℓ.hasFDerivAt.comp_hasDerivAt t (p.jet t T)
  have D' (t : ℝ) (T : t∈uIcc (0:ℝ) 1) : HasDerivAt (ℓ∘p.x) (g t) t :=
    D t (by simpa only [uIcc_of_le zero_le_one] using T)
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt D' (Gc.intervalIntegrable (0:ℝ) 1)
  rw [intervalIntegral.integral_const_mul,E] at A
  exact A

theorem ActualS1TemporalWrittenWord.length_le_same_native_clock
    {U : Set GeodesicState} (ρ : GeodesicState→ℝ) (Rc : Continuous ρ)
    (ℓ : SpaceTimeModel→L[ℝ]ℝ) (c : ℝ) (cmp : ∀ z∈U,c*ρ z≤ℓ z.2)
    {a b : SpaceTimeModel} {d : ℝ} (W : ActualS1TemporalWrittenWord U ρ a b d) :
    c*d≤ℓ b-ℓ a := by
  induction W with
  | nil => simp
  | push p h IH =>
      have D := p.length_le_native_clock ρ Rc ℓ c cmp
      linarith only [D,IH]

theorem ActualS1TemporalWrittenWord.source_phase_or_empty
    {U : Set GeodesicState} {ρ : GeodesicState→ℝ}
    {a b : SpaceTimeModel} {d : ℝ} (W : ActualS1TemporalWrittenWord U ρ a b d) :
    (a=b ∧ d=0)∨∃ z∈U,z.1=a := by
  induction W with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | push p _ IH =>
      right
      rcases IH with ⟨E,_⟩|H
      · exact ⟨(p.x 0,p.v 0),p.phase 0 ⟨le_rfl,zero_le_one⟩,E.symm⟩
      · exact H

/-- Where a native temporal chart provides a fixed causal clock,
the actual widened finite words have one length bound on that
chart. The nontrivial global compact thickening must furnish the
analogous statement across its own finite atlas. -/
def actualS1_written_temporal_path_length_system
    (U : Set GeodesicState) (ρ : GeodesicState→ℝ) (Rc : Continuous ρ)
    (ℓ : SpaceTimeModel→L[ℝ]ℝ) (c M : ℝ) (c0 : 0<c) (M0 : 0≤M)
    (cmp : ∀ z∈U,c*ρ z≤ℓ z.2)
    (bound : ∀ a b : GeodesicState,a∈U→b∈U→ℓ b.1-ℓ a.1≤M) :
    TemporalPathLengthSystem SpaceTimeModel where
  path := ActualS1TemporalWrittenWord U ρ
  reflect := ActualS1TemporalWrittenWord.nil
  compose := ActualS1TemporalWrittenWord.trans
  lengthBound := M/c
  nonnegBound := div_nonneg M0 c0.le
  bounded := by
    intro a b d W
    have Q := W.length_le_same_native_clock ρ Rc ℓ c cmp
    apply (le_div_iff₀ c0).mpr
    cases W with
    | nil => simpa only [zero_mul] using M0
    | push p W =>
        have leftmem : ∃ z∈U,z.1=a := by
          rcases W.source_phase_or_empty with ⟨E,_⟩|H
          · exact ⟨(p.x 0,p.v 0),p.phase 0 ⟨le_rfl,zero_le_one⟩,E.symm⟩
          · exact H
        obtain ⟨s,S,E⟩ := leftmem
        have M' := bound s (p.x 1,p.v 1) S (p.phase 1 ⟨zero_le_one,le_rfl⟩)
        change ℓ (p.x 1)-ℓ s.1≤M at M'
        rw [E] at M'
        simpa only [mul_comm] using Q.trans M'

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.ActualS1TemporalWrittenWord.trans
#print axioms EMClassification.Tod4.ActualS1TemporalWrittenPiece.length_le_native_clock
#print axioms EMClassification.Tod4.ActualS1TemporalWrittenWord.length_le_same_native_clock
#print axioms EMClassification.Tod4.actualS1_written_temporal_path_length_system