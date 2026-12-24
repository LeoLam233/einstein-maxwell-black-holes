import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A finite cover of the actual angular carrier is obtained before making
any radius choices for transversality. Its own native chart discs remain a
cover for every allowed enlargement, and their real boundary circles stay
in that same physical chart. No global reference sphere is introduced. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

abbrev OriginalNativeAnglePlane := ℝ×ℝ

def originalAngularDiscRadiusSq (c y : OriginalNativeAnglePlane) : ℝ :=
  (y.1-c.1)^2+(y.2-c.2)^2

theorem originalAngularDiscRadiusSq_continuous (c : OriginalNativeAnglePlane) :
    Continuous (originalAngularDiscRadiusSq c) := by
  unfold originalAngularDiscRadiusSq
  fun_prop

private theorem originalAngularClosedDisc_bounds_actual_prod_distance
    {c y : OriginalNativeAnglePlane} {r : ℝ} (r₀ : 0≤r)
    (h : originalAngularDiscRadiusSq c y≤r^2) : dist y c≤r := by
  have h₁ : (y.1-c.1)^2≤r^2 := le_trans (le_add_of_nonneg_right (sq_nonneg _)) h
  have h₂ : (y.2-c.2)^2≤r^2 := le_trans (le_add_of_nonneg_left (sq_nonneg _)) h
  have a (q : ℝ) (v : q^2≤r^2) : |q|≤r := by
    apply (sq_le_sq₀ (abs_nonneg _) r₀).mp
    simpa only [sq_abs] using v
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  exact ⟨a _ h₁,a _ h₂⟩

structure ActualOriginalNativeAngularDiscSeed (X : Type*) [TopologicalSpace X] where
  chart : OpenPartialHomeomorph X OriginalNativeAnglePlane
  center : X
  center_in : center∈chart.source
  inner : ℝ
  limit : ℝ
  inner_pos : 0 < inner
  inner_lt : inner < limit
  fits : ∀z,originalAngularDiscRadiusSq (chart center) z≤limit^2→z∈chart.target

namespace ActualOriginalNativeAngularDiscSeed
variable {X : Type*} [TopologicalSpace X] (D : ActualOriginalNativeAngularDiscSeed X)

def actualOpenDisc (r : ℝ) : Set X :=
  D.chart.source ∩ D.chart ⁻¹' {y | originalAngularDiscRadiusSq (D.chart D.center) y<r^2}

def actualClosedDisc (r : ℝ) : Set X :=
  D.chart.symm '' {y | originalAngularDiscRadiusSq (D.chart D.center) y≤r^2}

def realCircleColumn (r t : ℝ) : OriginalNativeAnglePlane :=
  ((D.chart D.center).1+r*Real.cos t,(D.chart D.center).2+r*Real.sin t)

def realCircle (r t : ℝ) : X := D.chart.symm (D.realCircleColumn r t)

def actualContour (r : ℝ) : Set X := D.realCircle r '' Icc (0:ℝ) (2*Real.pi)

theorem actualOpenDisc_isOpen (r : ℝ) : IsOpen (D.actualOpenDisc r) :=
  D.chart.continuousOn.isOpen_inter_preimage D.chart.open_source
    (isOpen_lt (originalAngularDiscRadiusSq_continuous _) continuous_const)

theorem center_mem_actualOpenDisc (r : ℝ) (rp : 0<r) : D.center∈D.actualOpenDisc r := by
  refine ⟨D.center_in,?_⟩
  change originalAngularDiscRadiusSq (D.chart D.center) (D.chart D.center)<r^2
  simpa [originalAngularDiscRadiusSq] using (sq_pos_of_pos rp)

theorem actualOpenDisc_mono {r s : ℝ} (rp : 0≤r) (rs : r≤s) :
    D.actualOpenDisc r⊆D.actualOpenDisc s :=
  fun _ h=>⟨h.1,h.2.trans_le ((sq_le_sq₀ rp (rp.trans rs)).2 rs)⟩

theorem actualClosedDisc_compact {r : ℝ} (rp : 0≤r) (rh : r≤D.limit) :
    IsCompact (D.actualClosedDisc r) := by
  let K := {z | originalAngularDiscRadiusSq (D.chart D.center) z≤r^2}
  have closed : IsClosed K := isClosed_le (originalAngularDiscRadiusSq_continuous _) continuous_const
  have inside : K⊆closedBall (D.chart D.center) r :=
    fun _ h=>mem_closedBall.mpr (originalAngularClosedDisc_bounds_actual_prod_distance rp h)
  have kc : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset closed inside
  exact kc.image_of_continuousOn (D.chart.continuousOn_symm.mono (fun z hz=>
    D.fits z (hz.trans ((sq_le_sq₀ rp (rp.trans rh)).2 rh))))

theorem realCircleColumn_radius (r t : ℝ) :
    originalAngularDiscRadiusSq (D.chart D.center) (D.realCircleColumn r t)=r^2 := by
  unfold originalAngularDiscRadiusSq realCircleColumn
  simp only [add_sub_cancel_left]
  calc
    _=r^2*(Real.cos t^2+Real.sin t^2) := by ring
    _=r^2 := by rw [Real.cos_sq_add_sin_sq,mul_one]

theorem same_real_circle_stays_in_its_chart_and_reads_its_native_columns {r : ℝ} (rp : 0≤r) (rh : r≤D.limit) (t : ℝ) :
    D.realCircle r t∈D.chart.source ∧ D.chart (D.realCircle r t)=D.realCircleColumn r t := by
  have E : D.realCircleColumn r t∈D.chart.target :=
    D.fits _ (by rw [D.realCircleColumn_radius]; exact (sq_le_sq₀ rp (rp.trans rh)).2 rh)
  exact ⟨D.chart.map_target E,D.chart.right_inv E⟩

theorem true_real_circle_is_continuous_and_its_actual_set_is_compact {r : ℝ} (rp : 0≤r) (rh : r≤D.limit) :
    Continuous (D.realCircle r) ∧ IsCompact (D.actualContour r) := by
  have cc : Continuous (D.realCircleColumn r) := by unfold realCircleColumn; fun_prop
  have into : ∀ t,D.realCircleColumn r t∈D.chart.target :=
    fun t=>D.fits _ (by rw [D.realCircleColumn_radius]; exact (sq_le_sq₀ rp (rp.trans rh)).2 rh)
  have h : Continuous (D.realCircle r) :=
    continuousOn_univ.mp (D.chart.continuousOn_symm.comp cc.continuousOn (fun t _=>into t))
  exact ⟨h,isCompact_Icc.image h⟩

theorem same_original_circle_angular_derivative_is_nonzero_and_has_zero_radial_read {r : ℝ}
    (rp : 0<r) (rh : r≤D.limit) (t : ℝ) :
    let v : OriginalNativeAnglePlane := (-r*Real.sin t,r*Real.cos t)
    HasDerivAt (D.chart ∘ D.realCircle r) v t ∧ v≠0 ∧
      HasDerivAt (fun u=>originalAngularDiscRadiusSq (D.chart D.center) (D.chart (D.realCircle r u))) 0 t := by
  dsimp only
  have E : D.chart ∘ D.realCircle r=D.realCircleColumn r :=
    funext fun u=>(D.same_real_circle_stays_in_its_chart_and_reads_its_native_columns rp.le rh u).2
  rw [E]
  refine ⟨?_,?_,?_⟩
  · unfold realCircleColumn
    have c := (Real.hasDerivAt_cos t).const_mul r
    have s := (Real.hasDerivAt_sin t).const_mul r
    have H := ((c.const_add (D.chart D.center).1).hasFDerivAt).prodMk
      ((s.const_add (D.chart D.center).2).hasFDerivAt)
    change HasFDerivAt _ (ContinuousLinearMap.toSpanSingleton ℝ (-r*Real.sin t,r*Real.cos t)) t
    convert H using 1
    apply ContinuousLinearMap.ext
    intro a
    apply Prod.ext <;> simp [ContinuousLinearMap.toSpanSingleton_apply] <;> ring
  · intro hz
    have h₁ : -r*Real.sin t=0 := congrArg Prod.fst hz
    have h₂ : r*Real.cos t=0 := congrArg Prod.snd hz
    have hsin : Real.sin t=0 := (mul_eq_zero.mp h₁).resolve_left (neg_ne_zero.mpr rp.ne')
    have hcos : Real.cos t=0 := (mul_eq_zero.mp h₂).resolve_left rp.ne'
    have no := Real.sin_sq_add_cos_sq t
    rw [hsin,hcos] at no
    norm_num at no
  · have p : (fun u=>originalAngularDiscRadiusSq (D.chart D.center) (D.chart (D.realCircle r u)))=(fun _ : ℝ=>r^2) := by
      funext u
      rw [(D.same_real_circle_stays_in_its_chart_and_reads_its_native_columns rp.le rh u).2,D.realCircleColumn_radius]
    rw [p]
    exact hasDerivAt_const _ _

end ActualOriginalNativeAngularDiscSeed

theorem every_actual_original_angular_chart_has_its_own_nested_positive_coordinate_discs
    {X : Type*} [TopologicalSpace X] [ChartedSpace OriginalNativeAnglePlane X] (p : X) :
    ∃ D : ActualOriginalNativeAngularDiscSeed X,D.center=p ∧ D.chart=chartAt OriginalNativeAnglePlane p := by
  let c := chartAt OriginalNativeAnglePlane p
  have hc : p∈c.source := mem_chart_source _ _
  obtain ⟨δ,hδ,inside⟩ := Metric.isOpen_iff.mp c.open_target (c p) (c.map_source hc)
  have pos : 0<δ/2 := half_pos hδ
  let D : ActualOriginalNativeAngularDiscSeed X :=
    { chart := c
      center := p
      center_in := hc
      inner := δ/4
      limit := δ/2
      inner_pos := div_pos hδ (by norm_num : (0:ℝ)<4)
      inner_lt := by linarith
      fits := by
        intro y h
        apply inside
        exact mem_ball.mpr ((originalAngularClosedDisc_bounds_actual_prod_distance pos.le h).trans_lt (half_lt_self hδ)) }
  exact ⟨D,rfl,rfl⟩

theorem the_same_compact_angular_carrier_has_a_finite_cover_kept_by_every_admissible_choice_of_native_disc_radii
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [ChartedSpace OriginalNativeAnglePlane X] :
    ∃ (P : Finset X) (D : X→ActualOriginalNativeAngularDiscSeed X),
      (∀p,(D p).center=p ∧ (D p).chart=chartAt OriginalNativeAnglePlane p) ∧
      ∀ r : X→ℝ,(∀p∈P,(D p).inner≤r p ∧ r p≤(D p).limit)→
        ∀ q,∃ p∈P,q∈(D p).actualOpenDisc (r p) := by
  classical
  choose D d using (fun p : X=>every_actual_original_angular_chart_has_its_own_nested_positive_coordinate_discs p)
  let W (p : X) := (D p).actualOpenDisc (D p).inner
  have C : (univ : Set X)⊆⋃ p,W p := by
    intro q _
    have E := (D q).center_mem_actualOpenDisc (D q).inner (D q).inner_pos
    rw [(d q).1] at E
    exact mem_iUnion.mpr ⟨q,E⟩
  obtain ⟨P,hP⟩ := isCompact_univ.elim_finite_subcover W (fun p=>(D p).actualOpenDisc_isOpen _) C
  refine ⟨P,D,d,?_⟩
  intro r bounds q
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hP (mem_univ q))
  obtain ⟨inP,mem⟩ := mem_iUnion.mp hp
  exact ⟨p,inP,(D p).actualOpenDisc_mono (D p).inner_pos.le (bounds p inP).1 mem⟩

#print axioms ActualOriginalNativeAngularDiscSeed.same_original_circle_angular_derivative_is_nonzero_and_has_zero_radial_read
#print axioms the_same_compact_angular_carrier_has_a_finite_cover_kept_by_every_admissible_choice_of_native_disc_radii
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
