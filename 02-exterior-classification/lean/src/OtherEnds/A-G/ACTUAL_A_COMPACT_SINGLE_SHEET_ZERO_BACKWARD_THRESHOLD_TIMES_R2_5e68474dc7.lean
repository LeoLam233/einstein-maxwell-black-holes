import TOD2_WEDGE_ACTUAL_ONE_SHEET_AFFINE_RANGE_BANDS_R2
import DOC_STATIONARY_CLOCK_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem a_compact_physical_zero_section_and_its_uniform_large_time_strict_affine_advance_pay_a_single_positive_transition_width_and_two_uniform_strict_tail_bounds_in_both_time_orientations
    {Y:Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    (ℓ:ℝ×Y→ℝ) (ct:Continuous ℓ) (atZero:∀y:Y,ℓ (0,y)=0)
    (A:ℝ)(_ap:0<A)(later:∀s t:ℝ,A≤t-s→∀y:Y,ℓ (s,y)<ℓ (t,y)):
    ∃δ:ℝ,0<δ ∧ ∀y:Y,δ<ℓ (A,y) ∧ ℓ (-A,y)< -δ ∧
      (∀s:ℝ,2*A≤s→δ<ℓ (s,y)) ∧ (∀s:ℝ,s≤ -(2*A)→ℓ (s,y)< -δ):=by
  let v:=fun y:Y=>min (ℓ (A,y)) (-(ℓ (-A,y)))
  have c(t:ℝ):Continuous fun y:Y=>ℓ (t,y):=ct.comp (continuous_const.prodMk continuous_id)
  have cv:Continuous v:=(c A).min (c (-A)).neg
  have positive(y:Y):0<v y:=by
    have p:=later 0 A (by linarith) y
    have n:=later (-A) 0 (by linarith) y
    rw [atZero] at p n
    exact lt_min p (neg_pos.mpr n)
  obtain ⟨y,_,small⟩:=isCompact_univ.exists_isMinOn (s:=univ) univ_nonempty cv.continuousOn
  let d:=v y/2
  have dp:0<d:=div_pos (positive y) (by norm_num)
  refine ⟨d,dp,?_⟩
  intro z
  have minimum:v y≤v z:=small (mem_univ z)
  have h:d<v z:=(show d<v y by dsimp [d];linarith [positive y]).trans_le minimum
  have hi:d<ℓ (A,z):=h.trans_le (min_le_left _ _)
  have low':d< -(ℓ (-A,z)):=h.trans_le (min_le_right _ _)
  have low:ℓ (-A,z)< -d:=by linarith
  exact ⟨hi,low,fun s hs=>hi.trans (later A s (by linarith) z),fun s hs=>(later s (-A) (by linarith) z).trans low⟩
end
end EMClassification
#print axioms EMClassification.a_compact_physical_zero_section_and_its_uniform_large_time_strict_affine_advance_pay_a_single_positive_transition_width_and_two_uniform_strict_tail_bounds_in_both_time_orientations
