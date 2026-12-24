import TOD4_S1_ACTUAL_TEMPORAL_NATIVE_TIMED_DISPLACED_WORD_R3
import TOD2_WEDGE_TEMPORAL_SUPREMUM_QUANTITATIVE_R3
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter Function MeasureTheory EMClassification.WedgeEdge
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

theorem ActualS1TemporalTimedPiece.length_le_native_clock
    {U : Set GeodesicState} (p : ActualS1TemporalTimedPiece U)
    (ρ : GeodesicState→ℝ) (Rc : Continuous ρ) (ℓ : SpaceTimeModel→L[ℝ]ℝ)
    (c : ℝ) (cmp : ∀ z∈U,c*ρ z≤ℓ z.2) :
    c*p.length ρ≤ℓ (p.x p.b)-ℓ (p.x 0) := by
  let f : ℝ→ℝ := fun t=>ρ (p.x t,p.v t)
  let g : ℝ→ℝ := fun t=>ℓ (p.v t)
  have Fc : ContinuousOn f (Icc (0:ℝ) p.b) := Rc.comp_continuousOn (p.xC.prodMk p.vC)
  have Gc : ContinuousOn g (Icc (0:ℝ) p.b) := ℓ.continuous.comp_continuousOn p.vC
  have A := intervalIntegral.integral_mono_on (μ:=(volume : Measure ℝ)) p.b0.le
    ((Fc.const_mul c).intervalIntegrable_of_Icc p.b0.le)
    (Gc.intervalIntegrable_of_Icc p.b0.le)
    (fun t T=>cmp (p.x t,p.v t) (p.phase t T))
  have D (t : ℝ) (T : t∈Icc (0:ℝ) p.b) : HasDerivAt (ℓ∘p.x) (g t) t :=
    ℓ.hasFDerivAt.comp_hasDerivAt t (p.jet t T)
  have D' (t : ℝ) (T : t∈uIcc (0:ℝ) p.b) : HasDerivAt (ℓ∘p.x) (g t) t :=
    D t (by simpa only [uIcc_of_le p.b0.le] using T)
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt D' (Gc.intervalIntegrable_of_Icc p.b0.le)
  rw [intervalIntegral.integral_const_mul,E] at A
  exact A

theorem ActualS1TemporalTimedWord.length_le_same_native_clock
    {U : Set GeodesicState} (ρ : GeodesicState→ℝ) (Rc : Continuous ρ)
    (ℓ : SpaceTimeModel→L[ℝ]ℝ) (c : ℝ) (cmp : ∀ z∈U,c*ρ z≤ℓ z.2)
    {a b : SpaceTimeModel} {d : ℝ} (W : ActualS1TemporalTimedWord U ρ a b d) :
    c*d≤ℓ b-ℓ a := by
  induction W with
  | empty => simp
  | extend p W IH =>
      have D := p.length_le_native_clock ρ Rc ℓ c cmp
      linarith only [D,IH]

theorem ActualS1TemporalTimedWord.source_phase_or_empty
    {U : Set GeodesicState} {ρ : GeodesicState→ℝ}
    {a b : SpaceTimeModel} {d : ℝ} (W : ActualS1TemporalTimedWord U ρ a b d) :
    (a=b ∧ d=0)∨∃ z∈U,z.1=a := by
  induction W with
  | empty => exact Or.inl ⟨rfl,rfl⟩
  | extend p W IH =>
      right
      rcases IH with ⟨E,_⟩|H
      · exact ⟨(p.x 0,p.v 0),p.phase 0 ⟨le_rfl,p.b0.le⟩,E.symm⟩
      · exact H

/-- Local clock bounds for real physically time-parameterized finite words.
The native velocity need only be continuous on that word's actual interval. -/
def actualS1_timed_temporal_path_length_system
    (U : Set GeodesicState) (ρ : GeodesicState→ℝ) (Rc : Continuous ρ)
    (ℓ : SpaceTimeModel→L[ℝ]ℝ) (c M : ℝ) (c0 : 0<c) (M0 : 0≤M)
    (cmp : ∀ z∈U,c*ρ z≤ℓ z.2)
    (bound : ∀ a b : GeodesicState,a∈U→b∈U→ℓ b.1-ℓ a.1≤M) :
    TemporalPathLengthSystem SpaceTimeModel where
  path := ActualS1TemporalTimedWord U ρ
  reflect := ActualS1TemporalTimedWord.empty
  compose := ActualS1TemporalTimedWord.trans
  lengthBound := M/c
  nonnegBound := div_nonneg M0 c0.le
  bounded := by
    intro a b d W
    have Q := W.length_le_same_native_clock ρ Rc ℓ c cmp
    apply (le_div_iff₀ c0).mpr
    cases W with
    | empty => simpa only [zero_mul] using M0
    | extend p W =>
        have leftmem : ∃ z∈U,z.1=a := by
          rcases W.source_phase_or_empty with ⟨E,_⟩|H
          · exact ⟨(p.x 0,p.v 0),p.phase 0 ⟨le_rfl,p.b0.le⟩,E.symm⟩
          · exact H
        obtain ⟨s,S,E⟩ := leftmem
        have M' := bound s (p.x p.b,p.v p.b) S (p.phase p.b ⟨p.b0.le,le_rfl⟩)
        change ℓ (p.x p.b)-ℓ s.1≤M at M'
        rw [E] at M'
        simpa only [mul_comm] using Q.trans M'

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.ActualS1TemporalTimedPiece.length_le_native_clock
#print axioms EMClassification.Tod4.ActualS1TemporalTimedWord.length_le_same_native_clock
#print axioms EMClassification.Tod4.actualS1_timed_temporal_path_length_system