import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-! A true compact convex disk with a marked interior centre has its
radial homeomorphism, not just an abstract compactness comparison.
The same map preserves the open disk and sends its actual round boundary
to the convex body's exact frontier. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Metric
open scoped Topology Pointwise
noncomputable section
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem the_centered_compact_convex_geometry_has_one_actual_radial_gauge_homeomorphism
    (K : Set E) (compact : IsCompact K) (convex : Convex ℝ K)
    (around : K∈𝓝 (0:E)) :
    ∃ e : E ≃ₜ E,e 0=0 ∧ ∀ x,gauge K (e x)=‖x‖ := by
  have ab : Absorbent ℝ K := absorbent_nhds_zero around
  have bounded : Bornology.IsVonNBounded ℝ K := compact.isVonNBounded (𝕜:=ℝ)
  have pos (x : E) (hx : x≠0) : 0<gauge K x := (gauge_pos ab bounded).2 hx
  have cg : Continuous (gauge K) := continuous_gauge convex around
  let f (x : E) := (‖x‖/gauge K x) • x
  let g (x : E) := (gauge K x/‖x‖) • x
  have f0 : f 0=0 := by simp [f]
  have g0 : g 0=0 := by simp [g]
  have fNorm (x : E) : ‖f x‖=(‖x‖/gauge K x)*‖x‖ := by
    change ‖(‖x‖/gauge K x) • x‖=(‖x‖/gauge K x)*‖x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _) (gauge_nonneg _))]
  have fGauge (x : E) : gauge K (f x)=‖x‖ := by
    by_cases hx : x=0
    · subst x
      rw [f0,gauge_zero,norm_zero]
    · change gauge K ((‖x‖/gauge K x) • x)=‖x‖
      rw [gauge_smul_of_nonneg (div_nonneg (norm_nonneg _) (gauge_nonneg _))]
      exact div_mul_cancel₀ _ (pos x hx).ne'
  have gNorm (x : E) : ‖g x‖=gauge K x := by
    by_cases hx : x=0
    · subst x
      rw [g0,gauge_zero,norm_zero]
    · change ‖(gauge K x/‖x‖) • x‖=gauge K x
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (gauge_nonneg _) (norm_nonneg _))]
      exact div_mul_cancel₀ _ (norm_pos_iff.mpr hx).ne'
  have gGauge (x : E) : gauge K (g x)=(gauge K x/‖x‖)*gauge K x := by
    change gauge K ((gauge K x/‖x‖) • x)=(gauge K x/‖x‖)*gauge K x
    exact gauge_smul_of_nonneg (div_nonneg (gauge_nonneg _) (norm_nonneg _)) x
  have ig : LeftInverse g f := by
    intro x
    by_cases hx : x=0
    · subst x
      rw [f0,g0]
    · have gp := pos x hx
      have np := norm_pos_iff.mpr hx
      change (gauge K (f x)/‖f x‖) • ((‖x‖/gauge K x) • x)=x
      rw [fGauge,fNorm,smul_smul]
      have one : (‖x‖/((‖x‖/gauge K x)*‖x‖))*(‖x‖/gauge K x)=1 := by
        field_simp [gp.ne',np.ne'] <;> ring
      rw [one,one_smul]
  have if' : RightInverse g f := by
    intro x
    by_cases hx : x=0
    · subst x
      rw [g0,f0]
    · have gp := pos x hx
      have np := norm_pos_iff.mpr hx
      change (‖g x‖/gauge K (g x)) • ((gauge K x/‖x‖) • x)=x
      rw [gNorm,gGauge,smul_smul]
      have one : (gauge K x/((gauge K x/‖x‖)*gauge K x))*(gauge K x/‖x‖)=1 := by
        field_simp [gp.ne',np.ne'] <;> ring
      rw [one,one_smul]
  obtain ⟨R,kr⟩ := compact.isBounded.subset_closedBall (0:E)
  let M := max 1 R
  have positive : 0<M := zero_lt_one.trans_le (le_max_left _ _)
  have mk : K⊆closedBall (0:E) M := kr.trans (closedBall_subset_closedBall (le_max_right _ _))
  have control (x : E) : ‖f x‖≤ M*‖x‖ := by
    by_cases hx : x=0
    · subst x
      rw [f0,norm_zero,mul_zero]
    · rw [fNorm]
      apply mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have lower : ‖x‖/M≤gauge K x := le_gauge_of_subset_closedBall ab positive.le mk
      exact (div_le_iff₀ (pos x hx)).mpr (by simpa only [mul_comm] using (div_le_iff₀ positive).mp lower)
  have fC : Continuous f := continuous_iff_continuousAt.mpr (by
    intro x
    by_cases hx : x=0
    · subst x
      refine Metric.continuousAt_iff.mpr (fun ε hε=>⟨ε/M,div_pos hε positive,?_⟩)
      intro y hy
      rw [f0,dist_zero_right]
      rw [dist_zero_right] at hy
      have hb := (lt_div_iff₀ positive).mp hy
      exact (control y).trans_lt (by simpa only [mul_comm] using hb)
    · exact (continuous_norm.continuousAt.div cg.continuousAt (pos x hx).ne').smul continuousAt_id)
  have gC : Continuous g := continuous_iff_continuousAt.mpr (by
    intro x
    by_cases hx : x=0
    · subst x
      refine Metric.continuousAt_iff.mpr (fun ε hε=>?_ )
      obtain ⟨d,hd,dprice⟩ := Metric.continuousAt_iff.mp (cg.continuousAt (x:=0)) ε hε
      refine ⟨d,hd,?_⟩
      intro y hy
      have result := dprice hy
      rw [g0,dist_zero_right,gNorm]
      rw [gauge_zero,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (gauge_nonneg _)] at result
      exact result
    · exact (cg.continuousAt.div continuous_norm.continuousAt (norm_pos_iff.mpr hx).ne').smul continuousAt_id)
  let T : E ≃ₜ E :=
    { toEquiv := ⟨f,g,ig,if'⟩
      continuous_toFun := fC
      continuous_invFun := gC }
  exact ⟨T,f0,fGauge⟩

theorem the_actual_centered_compact_convex_disk_matches_both_the_open_disk_and_round_frontier
    (K : Set E) (compact : IsCompact K) (convex : Convex ℝ K)
    (around : K∈𝓝 (0:E)) :
    ∃ e : closedBall (0:E) 1 ≃ₜ K,
      (∀ x : closedBall (0:E) 1,x.val∈ball (0:E) 1 ↔ (e x).val∈interior K) ∧
      (∀ x : closedBall (0:E) 1,x.val∈sphere (0:E) 1 ↔ (e x).val∈frontier K) := by
  obtain ⟨T,_,reads⟩ :=
    the_centered_compact_convex_geometry_has_one_actual_radial_gauge_homeomorphism K compact convex around
  have setExact (x : E) : x∈closedBall (0:E) 1↔T x∈K := by
    rw [mem_closedBall,dist_zero_right,←reads x,gauge_le_one_iff_mem_closure convex around,compact.isClosed.closure_eq]
  let e : closedBall (0:E) 1 ≃ₜ K := T.subtype setExact
  have read (x : closedBall (0:E) 1) : (e x).val=T x.val := rfl
  refine ⟨e,fun x=>?_,fun x=>?_⟩
  · rw [mem_ball,dist_zero_right,read,←reads x.val,gauge_lt_one_iff_mem_interior convex around]
  · rw [mem_sphere,dist_zero_right,read,←reads x.val,gauge_eq_one_iff_mem_frontier convex around]

theorem the_exact_convex_disk_keeps_the_same_physical_centre_and_round_boundary_in_the_original_plane
    (K : Set (ℝ×ℝ)) (compact : IsCompact K) (convex : Convex ℝ K) {p : ℝ×ℝ}
    (centre : p∈interior K) :
    ∃ e : closedBall (0:ℂ) 1 ≃ₜ K,
      (∀ x : closedBall (0:ℂ) 1,x.val∈ball (0:ℂ) 1 ↔ (e x).val∈interior K) ∧
      (∀ x : closedBall (0:ℂ) 1,x.val∈sphere (0:ℂ) 1 ↔ (e x).val∈frontier K) := by
  let T : ℂ ≃ₜ (ℝ×ℝ) := Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.addLeft p)
  have form (z : ℂ) : T z=p+Complex.equivRealProdCLM z := rfl
  let A := T ⁻¹' K
  have eq : A=T.symm '' K := by
    ext z
    constructor
    · intro hz
      exact ⟨T z,hz,T.symm_apply_apply z⟩
    · rintro ⟨y,hy,rfl⟩
      change T (T.symm y)∈K
      rwa [T.apply_symm_apply]
  have Ac : IsCompact A := eq.symm ▸ compact.image T.symm.continuous
  have Av : Convex ℝ A := by
    intro u hu v hv s t hs ht st
    have geom : T (s • u+t • v)=s • T u+t • T v := by
      simp only [form,map_add,map_smul,smul_add]
      rw [add_add_add_comm,←add_smul,st,one_smul]
    change T (s • u+t • v)∈K
    rw [geom]
    exact convex (show T u∈K from hu) (show T v∈K from hv) hs ht st
  have inner (z : ℂ) : z∈interior A↔T z∈interior K := by
    change z∈interior (T ⁻¹' K)↔z∈T ⁻¹' interior K
    rw [T.preimage_interior]
  have boundary (z : ℂ) : z∈frontier A↔T z∈frontier K := by
    change z∈frontier (T ⁻¹' K)↔z∈T ⁻¹' frontier K
    rw [T.preimage_frontier]
  have an : A∈𝓝 (0:ℂ) := mem_interior_iff_mem_nhds.mp ((inner 0).2 (by simpa only [form,map_zero,add_zero] using centre))
  obtain ⟨e,inOpen,inBoundary⟩ := the_actual_centered_compact_convex_disk_matches_both_the_open_disk_and_round_frontier A Ac Av an
  let same : A ≃ₜ K := T.subtype (fun _=>Iff.rfl)
  exact ⟨e.trans same,fun x=>(inOpen x).trans (inner (e x).val),
    fun x=>(inBoundary x).trans (boundary (e x).val)⟩

#print axioms the_actual_centered_compact_convex_disk_matches_both_the_open_disk_and_round_frontier
#print axioms the_exact_convex_disk_keeps_the_same_physical_centre_and_round_boundary_in_the_original_plane

#print axioms the_centered_compact_convex_geometry_has_one_actual_radial_gauge_homeomorphism
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
