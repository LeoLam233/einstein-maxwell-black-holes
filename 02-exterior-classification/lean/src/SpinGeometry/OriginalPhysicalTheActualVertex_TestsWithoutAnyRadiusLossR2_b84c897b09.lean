import C30RSeatSpin.OriginalPhysicalTheSameNativeTreeCotreeCutHasItsActualThreeQuarterLevelAndOnlyItsOwnPhysicalEdgeContactsR2

/-! Before identifying the true radial vertex room with a disk, make
its exact two competing cuts explicit. The first is the old vertex
weight tying the largest other weight; the second is precisely the
physical three-quarter cut. The guard in the denominator is below the
closed radial interval's only bound that could affect this test. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

def actualNativeVertexCapRadius (m s : ℝ) : ℝ :=
  min (1/(1+m)) ((1/4)/max (1-s) (1/4))

theorem actual_native_vertex_cap_is_continuous_in_both_true_angle_maxima :
    Continuous (fun z : ℝ×ℝ=>actualNativeVertexCapRadius (max 0 z.1) z.2) := by
  unfold actualNativeVertexCapRadius
  apply Continuous.min
  · apply continuous_const.div (by fun_prop)
    intro x
    have h : 0≤max 0 x.1 := le_max_left _ _
    linarith
  · apply continuous_const.div (by fun_prop)
    intro x
    have h : (1:ℝ)/4≤max (1-x.2) (1/4) := le_max_right _ _
    linarith

theorem actual_native_vertex_cap_has_positive_radius_and_its_exact_closed_and_open_native_tests
    {m s r : ℝ} (hm : 0<m) (rr : 0≤r) (ru : r≤1) :
    0<actualNativeVertexCapRadius m s ∧ actualNativeVertexCapRadius m s<1 ∧
    (r≤actualNativeVertexCapRadius m s ↔ r*m≤1-r ∧ r*(1-s)≤1/4) ∧
    (r<actualNativeVertexCapRadius m s ↔ r*m<1-r ∧ r*(1-s)<1/4) := by
  let p := 1+m
  let q := max (1-s) (1/4)
  have pp : 0<p := by dsimp [p]; linarith
  have qq : 0<q := (show (0:ℝ)<1/4 by norm_num).trans_le (le_max_right _ _)
  have q4 : (1:ℝ)/4≤q := le_max_right _ _
  have first_lt_one : 1/p<1 := by
    rw [div_lt_iff₀ pp]
    dsimp [p]
    linarith
  have rad : actualNativeVertexCapRadius m s=min (1/p) ((1/4)/q) := rfl
  refine ⟨?_,?_ ,?_ ,?_⟩
  · rw [rad,lt_min_iff]
    exact ⟨div_pos zero_lt_one pp,div_pos (by norm_num) qq⟩
  · rw [rad]
    exact (min_le_left _ _).trans_lt first_lt_one
  · rw [rad,le_min_iff,le_div_iff₀ pp,le_div_iff₀ qq]
    have eq : r*q=max (r*(1-s)) (r*(1/4)) := by
      dsimp [q]
      exact mul_max_of_nonneg (1-s) (1/4) rr
    have hrp : r*p=r+r*m := mul_add _ _ _ |>.trans (by rw [mul_one])
    have r4 : r*(1/4)≤(1:ℝ)/4 := by linarith only [ru]
    rw [eq,max_le_iff,hrp]
    constructor <;> rintro ⟨a,b⟩
    · exact ⟨by linarith only [a],b.1⟩
    · exact ⟨by linarith only [a],b,r4⟩
  · rw [rad,lt_min_iff,lt_div_iff₀ pp,lt_div_iff₀ qq]
    have eq : r*q=max (r*(1-s)) (r*(1/4)) := by
      dsimp [q]
      exact mul_max_of_nonneg (1-s) (1/4) rr
    have hrp : r*p=r+r*m := mul_add _ _ _ |>.trans (by rw [mul_one])
    rw [eq,max_lt_iff,hrp]
    constructor <;> rintro ⟨a,b⟩
    · exact ⟨by linarith only [a],b.1⟩
    · have strict : r<1 := by
        have h : r*p<1 := by rw [hrp]; linarith only [a]
        exact ((lt_div_iff₀ pp).2 h).trans first_lt_one
      exact ⟨by linarith only [a],b,by linarith only [strict]⟩

theorem actual_native_vertex_cap_endpoint_is_exactly_the_old_weight_tie_or_the_original_cut
    {m s r : ℝ} (hm : 0<m) (rr : 0≤r) (ru : r≤1)
    (inRoom : r≤actualNativeVertexCapRadius m s) :
    r=actualNativeVertexCapRadius m s ↔ r*m=1-r ∨ r*(1-s)=1/4 := by
  obtain ⟨_,_,weak,strict⟩ := actual_native_vertex_cap_has_positive_radius_and_its_exact_closed_and_open_native_tests hm rr ru
  obtain ⟨a,b⟩ := weak.1 inRoom
  constructor
  · intro rmax
    by_contra! nh
    have light := strict.2 ⟨lt_of_le_of_ne a nh.1,lt_of_le_of_ne b nh.2⟩
    exact (not_lt_of_ge rmax.ge) light
  · intro sides
    refine le_antisymm inRoom (le_of_not_gt (fun light=>?_))
    obtain ⟨lt,mt⟩ := strict.1 light
    exact sides.elim (fun h=>(ne_of_lt lt) h) (fun h=>(ne_of_lt mt) h)

#print axioms actual_native_vertex_cap_has_positive_radius_and_its_exact_closed_and_open_native_tests
#print axioms actual_native_vertex_cap_endpoint_is_exactly_the_old_weight_tie_or_the_original_cut
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
