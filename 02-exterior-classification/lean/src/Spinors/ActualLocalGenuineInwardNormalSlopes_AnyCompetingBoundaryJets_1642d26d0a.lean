import integration_tod3.SpinActualTheCompactFaceConsumesOnlyInwardFirstDerivativesOfTheTrueOriginalMaxwellAndSpinorFieldsWithNoExtensionAcrossTheReflection

/-! In the normal-flux estimate no global family of Maxwell derivative
traces is needed. On the original open side the actual scalar has its
ordinary normal derivative. Locally uniform bounds in genuine crossing
rooms give a finite constant on the compact angular front; continuity
of the three scalar values at the physical face then gives their linear
vanishing. The proof makes no choices of a derivative at the seam. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 RestHarmonic PairedGeometry
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7800000

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]

def ActualInwardLocalNormalSlopeBound (s : ℝ) (f : Ω×ℝ→ℝ) : Prop :=
  ∀ p∈((univ : Set Ω)×ˢIcc (0:ℝ) s),∃ (O : Set (Ω×ℝ)) (B : ℝ),
    IsOpen O ∧ p∈O ∧ 0≤B ∧ ∀ q∈O,q.2∈Ioo (0:ℝ) s→
      ∃ v : ℝ,HasDerivAt (fun y=>f (q.1,y)) v q.2 ∧ |v|≤B

omit [CompactSpace Ω] in
theorem actual_spin_the_same_native_scalar_room_and_genuine_outward_coordinate_provide_the_original_inward_normal_slope_without_gluing
    (s : ℝ) (f : Ω×ℝ→ℝ)
    (rooms : ∀ p∈((univ : Set Ω)×ˢIcc (0:ℝ) s),
      ∃ (O : Set (Ω×ℝ)) (W : Set SpaceModel) (coordinates normal : Ω×ℝ→SpaceModel) (r : SpaceModel→ℝ),
        IsOpen O ∧ p∈O ∧ IsOpen W ∧ ContinuousOn coordinates O ∧ ContinuousOn normal O ∧ MapsTo coordinates O W ∧
        ContDiffOn ℝ ∞ r W ∧
        ∀ q∈O,q.2∈Ioo (0:ℝ) s→
          f q=r (coordinates q) ∧ HasDerivAt (fun l=>coordinates (q.1,l)) (normal q) q.2) :
    ActualInwardLocalNormalSlopeBound s f := by
  intro p hp
  obtain ⟨O,W,coordinates,normal,r,Oo,po,Wo,cc,nc,loc,rs,one⟩ := rooms p hp
  let L := fun q=>(fderiv ℝ r (coordinates q)) (normal q)
  have Lc : ContinuousOn L O :=
    ((((rs.fderiv_of_isOpen Wo (by simp : ∞+1≤∞)).continuousOn).comp cc loc).clm_apply nc)
  let B := |L p|+1
  let U := O∩(fun q=>|L q|) ⁻¹' Iio B
  have Uo : IsOpen U := Lc.abs.isOpen_inter_preimage Oo isOpen_Iio
  have Bp : |L p|<B := lt_add_of_pos_right _ zero_lt_one
  refine ⟨U,B,Uo,⟨po,Bp⟩,(abs_nonneg (L p)).trans Bp.le,fun q hq qs=>?_⟩
  have co : Continuous (fun l : ℝ=>(q.1,l)) := continuous_const.prodMk continuous_id
  have near : ∀ᶠ l in 𝓝 q.2,(q.1,l)∈O ∧ l∈Ioo (0:ℝ) s :=
    ((co.continuousAt (x:=q.2)).tendsto.eventually (Oo.eventually_mem hq.1)).and (isOpen_Ioo.eventually_mem qs)
  have eq : (fun l=>f (q.1,l))=ᶠ[𝓝 q.2]fun l=>r (coordinates (q.1,l)) :=
    near.mono (fun l hl=>(one (q.1,l) hl.1 hl.2).1)
  have rd := ((rs (coordinates q) (loc hq.1)).contDiffAt (Wo.mem_nhds (loc hq.1))).differentiableAt (by simp)
  have slope := rd.hasFDerivAt.comp_hasDerivAt q.2 (one q hq.1 qs).2
  exact ⟨L q,slope.congr_of_eventuallyEq eq,hq.2.le⟩

theorem actual_spin_original_continuous_zero_face_values_and_local_inward_normal_price_pay_one_uniform_linear_band_with_no_boundary_derivative
    (s : ℝ) (f : Ω×ℝ→ℝ) (F : ContinuousOn f ((univ : Set Ω)×ˢIcc (0:ℝ) s))
    (z : ∀ a,f (a,0)=0) (P : ActualInwardLocalNormalSlopeBound s f) :
    ∃ C : ℝ,0≤C ∧ ∀ a y,y∈Icc (0:ℝ) s→|f (a,y)|≤C*y := by
  classical
  let K := (univ : Set Ω)×ˢIcc (0:ℝ) s
  have Kc : IsCompact K := isCompact_univ.prod isCompact_Icc
  choose O B openO memO B₀ price using (fun p:K=>P p.val p.property)
  obtain ⟨J,hJ⟩ := Kc.elim_finite_subcover O openO
    (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,memO ⟨x,hx⟩⟩)
  let C := ∑ j∈J,B j
  have C₀ : 0≤C := Finset.sum_nonneg (fun j _=>B₀ j)
  have all (a : Ω) (y : ℝ) (hy : y∈Ioo (0:ℝ) s) :
      ∃ v : ℝ,HasDerivAt (fun l=>f (a,l)) v y ∧ |v|≤C := by
    have ay : (a,y)∈K := ⟨mem_univ _,hy.1.le,hy.2.le⟩
    obtain ⟨j,H⟩ := mem_iUnion.mp (hJ ay)
    obtain ⟨ji,H⟩ := mem_iUnion.mp H
    obtain ⟨v,hv,bv⟩ := price j (a,y) H hy
    exact ⟨v,hv,bv.trans (Finset.single_le_sum (fun i _=>B₀ i) ji)⟩
  refine ⟨C,C₀,fun a y hy=>?_⟩
  by_cases e : y=0
  · rw [e,z,abs_zero,mul_zero]
  · have yp : 0<y := lt_of_le_of_ne hy.1 (fun h=>e h.symm)
    have Cc : ContinuousOn (fun l=>f (a,l)) (Icc (0:ℝ) y) :=
      F.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ h=>⟨mem_univ _,h.1,h.2.trans hy.2⟩)
    have hd (l : ℝ) (hl : l∈Ioo (0:ℝ) y) :
        ∃ v : ℝ,HasDerivAt (fun k=>f (a,k)) v l ∧ |v|≤C := all a l ⟨hl.1,hl.2.trans_le hy.2⟩
    simpa only [z,sub_zero] using rest_mass_actual_lipschitz_scalar_inside_interval (fun k=>f (a,k)) 0 y C yp Cc hd

theorem actual_spin_the_two_genuine_original_switched_normal_currents_are_linear_from_local_inward_slope_bounds_and_only_continuous_face_values
    (s : ℝ) (u w t e z : Ω×ℝ→ℝ) :
    let K := (univ : Set Ω)×ˢIcc (0:ℝ) s
    (∀ f∈({u,w,t,e,z}:Set (Ω×ℝ→ℝ)),ContinuousOn f K) →
    (∀ q∈K,0≤u q ∧ 0≤w q) →
    (∀ a,u (a,0)=w (a,0) ∧ t (a,0)=0 ∧ z (a,0)=0) →
    ActualInwardLocalNormalSlopeBound s (fun q=>u q-w q) →
    ActualInwardLocalNormalSlopeBound s t → ActualInwardLocalNormalSlopeBound s z →
    ∃ C : ℝ,0≤C ∧ ∀ q∈K,|pairedNormalFlux (u q) (w q) (t q) (e q) (z q)|≤C*q.2 ∧
      |pairedNormalFlux (w q) (u q) (t q) (e q) (z q)|≤C*q.2 := by
  intro K S H face diff time shift
  have uS := S u (by simp)
  have wS := S w (by simp)
  have eS := S e (by simp)
  obtain ⟨A₁,p₁,h₁⟩ := actual_spin_original_continuous_zero_face_values_and_local_inward_normal_price_pay_one_uniform_linear_band_with_no_boundary_derivative
    s (fun q=>u q-w q) (uS.sub wS) (fun a=>sub_eq_zero.mpr (face a).1) diff
  obtain ⟨A₂,p₂,h₂⟩ := actual_spin_original_continuous_zero_face_values_and_local_inward_normal_price_pay_one_uniform_linear_band_with_no_boundary_derivative
    s t (S t (by simp)) (fun a=>(face a).2.1) time
  obtain ⟨A₃,p₃,h₃⟩ := actual_spin_original_continuous_zero_face_values_and_local_inward_normal_price_pay_one_uniform_linear_band_with_no_boundary_derivative
    s z (S z (by simp)) (fun a=>(face a).2.2) shift
  let F := fun q=>u q+w q+|e q|
  have Kc : IsCompact K := isCompact_univ.prod isCompact_Icc
  obtain ⟨G,hG⟩ := (Kc.image_of_continuousOn ((uS.add wS).add eS.abs)).bddAbove
  let A := 1+|G|+A₁+A₂+A₃
  have one : 1≤A := by dsimp only [A];linarith only [abs_nonneg G,p₁,p₂,p₃]
  have Gp : G≤A := by dsimp only [A];linarith only [le_abs_self G,p₁,p₂,p₃]
  have B₁ : A₁≤A := by dsimp only [A];linarith only [abs_nonneg G,p₂,p₃]
  have B₂ : A₂≤A := by dsimp only [A];linarith only [abs_nonneg G,p₁,p₃]
  have B₃ : A₃≤A := by dsimp only [A];linarith only [abs_nonneg G,p₁,p₂]
  have A₀ : 0≤A := zero_le_one.trans one
  refine ⟨2*A^3+A^2,by positivity,fun q hq=>?_⟩
  have Fq : F q≤A := (hG ⟨q,hq,rfl⟩).trans Gp
  have F₁ : u q+w q≤A := (le_add_of_nonneg_right (abs_nonneg _)).trans Fq
  have F₂ : |e q|≤A := (le_add_of_nonneg_left (add_nonneg (H q hq).1 (H q hq).2)).trans Fq
  exact actual_spin_the_actual_Maxwell_folded_flux_vanishes_linearly_at_the_seam_in_either_order_without_differentiating_the_switch
    (u q) (w q) (t q) (e q) (z q) q.2 A hq.2.1 one (H q hq).1 (H q hq).2 F₁
    ((h₁ q.1 q.2 hq.2).trans (mul_le_mul_of_nonneg_right B₁ hq.2.1))
    ((h₂ q.1 q.2 hq.2).trans (mul_le_mul_of_nonneg_right B₂ hq.2.1)) F₂
    ((h₃ q.1 q.2 hq.2).trans (mul_le_mul_of_nonneg_right B₃ hq.2.1))

#print axioms actual_spin_the_same_native_scalar_room_and_genuine_outward_coordinate_provide_the_original_inward_normal_slope_without_gluing
#print axioms actual_spin_original_continuous_zero_face_values_and_local_inward_normal_price_pay_one_uniform_linear_band_with_no_boundary_derivative
#print axioms actual_spin_the_two_genuine_original_switched_normal_currents_are_linear_from_local_inward_slope_bounds_and_only_continuous_face_values
end
end EMClassification.Tod3.SpinEnd
