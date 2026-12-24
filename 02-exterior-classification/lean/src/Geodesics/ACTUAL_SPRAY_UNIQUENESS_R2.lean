import GEODESIC_ACTUAL_WRITTEN_SPRAY_REGULARITY
import GEODESIC_ACTUAL_AFFINE_TIME_SCALE
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Set Filter
open scoped Manifold Topology ContDiff
namespace EMClassification

def RegularSpray (G : Cov2) (O : Set SpaceTimeModel) : Prop :=
  ∀ x : GeodesicState, x.1 ∈ O → ContDiffAt ℝ 1 (geodesicField G) x

theorem actualWritten_regularSpray
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target) :
    RegularSpray (coordTensor g p) O := by
  intro x hx
  have hopen : IsOpen ((Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹'
      (extChartAt STModel p).target) := (isOpen_extChartAt_target p).preimage
    (continuous_fst : Continuous (Prod.fst : GeodesicState → SpaceTimeModel))
  exact ((actualWrittenGeodesicField_contDiffOn g hg hL p).of_le
    (show (1 : WithTop ENat) ≤ ∞ by simp)).contDiffAt (hopen.mem_nhds (ho hx))

/-- Uniqueness along the compact union of the two actual trajectories.
Only local smoothness on the coordinate domain is required. -/
theorem trueGeodesicArc_unique {G : Cov2} {O : Set SpaceTimeModel}
    (hG : RegularSpray G O) {f g : ℝ → GeodesicState} {a b : ℝ}
    (hf : TrueGeodesicArc G O f (Icc a b)) (hg : TrueGeodesicArc G O g (Icc a b))
    (ha : f a = g a) : EqOn f g (Icc a b) := by
  have hfc : ContinuousOn f (Icc a b) :=
    fun _ h => (hf _ h).2.continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) :=
    fun _ h => (hg _ h).2.continuousAt.continuousWithinAt
  let K := f '' Icc a b ∪ g '' Icc a b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hfc).union
    (isCompact_Icc.image_of_continuousOn hgc)
  have hL : LocallyLipschitzOn K (geodesicField G) := by
    intro x hx
    have hxO : x.1 ∈ O := by
      rcases hx with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · exact (hf t ht).1
      · exact (hg t ht).1
    obtain ⟨L,U,hU,hLU⟩ := (hG x hxO).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hLU⟩
  obtain ⟨L,hL'⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hL
  refine ODE_solution_unique_of_mem_Icc_right
    (v:=fun _ => geodesicField G) (s:=fun _ => K) (fun _ _ => hL')
    hfc ?_ ?_ hgc ?_ ?_ ha
  · exact fun t ht => (hf t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt
  · exact fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩
  · exact fun t ht => (hg t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt
  · exact fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩

end EMClassification
#print axioms EMClassification.actualWritten_regularSpray
#print axioms EMClassification.trueGeodesicArc_unique
