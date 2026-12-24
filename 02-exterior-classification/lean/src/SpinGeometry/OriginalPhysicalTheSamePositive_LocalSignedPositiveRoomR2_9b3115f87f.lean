import C30RSeatSpin.OriginalPhysicalTheSameSignedFiniteGraphHasItsOwnSmoothClockFreeUnitNormalFromItsOriginalRegularTimelikeAxis
import Mathlib.Topology.Compactness.Compact

/-! The positive physical Gram and the signed clock-free graph Gram
are compared in one genuine spatial chart. Equality extends to the
same seam along the positive side, never by asserting an original
event beyond the positive wedge. Compact unit directions then keep
the positive Gram on a smaller whole signed room. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Matrix Tod4 SpinClifford SpinEnd RestHarmonic ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6400

private theorem the_actual_three_dimensional_positive_quadratic_survives_in_a_whole_matrix_neighborhood
    (g : SpinRealMatrix) (pos : ∀v : Tangent,v≠0→0<spinPhysicalQuadratic g v) :
    ∃ V : Set SpinRealMatrix,IsOpen V ∧ g∈V ∧
      ∀ h∈V,∀v : Tangent,v≠0→0<spinPhysicalQuadratic h v := by
  let K := Metric.sphere (0:SpaceModel) 1
  let eval : SpinRealMatrix×SpaceModel→ℝ := fun z=>spinPhysicalQuadratic z.1 z.2.ofLp
  have con : Continuous eval := by
    have vc (i : Ix3) : Continuous (fun z : SpinRealMatrix×SpaceModel=>z.2 i) :=
      (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Ix3=>ℝ) i).continuous.comp continuous_snd
    have gc (i j : Ix3) : Continuous (fun z : SpinRealMatrix×SpaceModel=>z.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    change Continuous (fun z : SpinRealMatrix×SpaceModel=>∑ i:Ix3,∑ j:Ix3,z.1 i j*z.2 i*z.2 j)
    exact continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>((gc i j).mul (vc i)).mul (vc j)))
  let O := {z : SpinRealMatrix×SpaceModel | 0<eval z}
  have oo : IsOpen O := isOpen_lt continuous_const con
  have whole : ({g} : Set SpinRealMatrix) ×ˢ K⊆O := by
    rintro ⟨h,v⟩ ⟨hh,hv⟩
    have nv : ‖v‖=1 := by simpa only [K,Metric.mem_sphere,dist_zero_right] using hv
    have nz : v≠0 := fun e=>by simpa only [e,norm_zero,zero_ne_one] using nv
    have nz' : v.ofLp≠0 := fun e=>nz (congrArg (WithLp.toLp 2) e)
    change 0<spinPhysicalQuadratic h v.ofLp
    have hg : h=g := hh
    rw [hg]
    exact pos v.ofLp nz'
  obtain ⟨V,W,vo,_,vg,kw,sub⟩ := generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) oo whole
  refine ⟨V,vo,vg (mem_singleton g),?_⟩
  intro h hh v vn
  let v₀ : SpaceModel := WithLp.toLp 2 v
  have v₀n : v₀≠0 := fun e=>vn (congrArg (fun u : SpaceModel=>u.ofLp) e)
  have rp : 0<‖v₀‖ := norm_pos_iff.mpr v₀n
  let a := ‖v₀‖⁻¹
  let u := a • v₀
  have uk : u∈K := by
    change dist u 0=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]
    exact inv_mul_cancel₀ rp.ne'
  have hu : 0<spinPhysicalQuadratic h u.ofLp :=
    sub (show (h,u)∈V×ˢW from ⟨hh,kw uk⟩)
  have eq : spinPhysicalQuadratic h u.ofLp=a^2*spinPhysicalQuadratic h v := by
    have r (i : Ix3) : u.ofLp i=a*v i := rfl
    simp only [spinPhysicalQuadratic,r,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [eq] at hu
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos (inv_pos.mpr rp))).mp hu

variable {X : Type*} [TopologicalSpace X] {A : ActualSpatialMetricAtlas X}

theorem the_actual_positive_finite_half_fixes_its_clock_free_Gram_at_the_same_measured_seam_and_on_a_whole_locally_positive_two_sided_room
    (p : X) (O P : Set SpaceModel) (oo : IsOpen O) (ps : P⊆O) (view : O⊆(A.chart p).target)
    (x : SpaceModel) (xo : x∈O) (xp : x∈closure P)
    (B : SpaceModel→ChartBilinear) (T : SpaceModel→SpaceTimeModel)
    (J : SpaceModel→SpaceModel→L[ℝ]SpaceTimeModel) (d : SpaceModel→ℝ)
    (bc : ContDiffOn ℝ ∞ B O) (tc : ContDiffOn ℝ ∞ T O)
    (jc : ContDiffOn ℝ ∞ J O) (dc : ContDiffOn ℝ ∞ d O)
    (pos : ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v) :
    let q := fun y=>1+B y (T y) (T y)
    let G₀ := fun y=>nativeOriginalEndCylinderRankForm (B y) (T y) (d y)
    let H := fun y=>actualNativeFiniteFaceGram (G₀ y) (fun i=>J y (endUnitAxis i))
    (∀y∈O,q y≠0) → (∀y∈P,H y=A.metric p y) →
    H x=A.metric p x ∧
    ∃ W : Set SpaceModel,IsOpen W ∧ x∈W ∧ W⊆O ∧
      ∀y∈W,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (H y) v := by
  intro q G₀ H qn read
  have TPair : ContDiffOn ℝ ∞ (fun y=>B y (T y) (T y)) O := (bc.clm_apply tc).clm_apply tc
  have qS : ContDiffOn ℝ ∞ q O := contDiffOn_const.add TPair
  have cs : ContDiffOn ℝ ∞ (fun y=>(2+B y (T y) (T y))/(q y)^2) O :=
    (contDiffOn_const.add TPair).div (qS.pow 2) (fun y hy=>pow_ne_zero 2 (qn y hy))
  have cols (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>J y (endUnitAxis i)) O :=
    jc.clm_apply contDiffOn_const
  have hn (i j : Ix3) : ContinuousOn (fun y=>H y i j) O := by
    let I := fun y=>J y (endUnitAxis i)
    let L := fun y=>J y (endUnitAxis j)
    have sm := dc.mul ((((bc.clm_apply (cols i)).clm_apply (cols j))).sub
      ((cs.mul ((bc.clm_apply tc).clm_apply (cols i))).mul ((bc.clm_apply tc).clm_apply (cols j))))
    have e (z : SpaceModel) : H z i j=
      d z*(B z (I z) (L z)-((2+B z (T z) (T z))/(q z)^2)*B z (T z) (I z)*B z (T z) (L z)) :=
      the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression
        (B z) (T z) (d z) (I z) (L z)
    exact (sm.congr (fun y _=>e y)).continuousOn
  have eq : H x=A.metric p x := by
    haveI : NeBot (𝓝[P] x) := mem_closure_iff_nhdsWithin_neBot.mp xp
    ext i j
    have l : Tendsto (fun y=>H y i j) (𝓝[P] x) (𝓝 (H x i j)) := ((hn i j) x xo).mono ps
    have r : Tendsto (fun y=>A.metric p y i j) (𝓝[P] x) (𝓝 (A.metric p x i j)) :=
      (((A.metricSmooth p i j).continuousOn.mono view) x xo).mono ps
    have t : (fun y=>H y i j)=ᶠ[𝓝[P] x](fun y=>A.metric p y i j) :=
      Filter.Eventually.mono (show ∀ᶠy in 𝓝[P] x,y∈P from self_mem_nhdsWithin)
        (fun y hy=>congrArg (fun Z : SpinRealMatrix=>Z i j) (read y hy))
    exact tendsto_nhds_unique_of_eventuallyEq l r t
  obtain ⟨V,vo,inV,keep⟩ := the_actual_three_dimensional_positive_quadratic_survives_in_a_whole_matrix_neighborhood
    (A.metric p x) pos
  have hc : ContinuousOn H O := continuousOn_pi.2 (fun i=>continuousOn_pi.2 (hn i))
  have xv : H x∈V := by rw [eq];exact inV
  refine ⟨eq, O∩H ⁻¹' V,hc.isOpen_inter_preimage oo vo,⟨xo,xv⟩,inter_subset_left,?_⟩
  intro y hy
  exact keep (H y) hy.2

#print axioms the_actual_positive_finite_half_fixes_its_clock_free_Gram_at_the_same_measured_seam_and_on_a_whole_locally_positive_two_sided_room
end
end EMClassification.Tod3.C30RSeatFlux
