import _native_ldh_flux_15.C30RSeatFluxEnds

/-! The first real-potential row is the manuscript eq:potgrad, da = -n E1 + X × B1,
rather than the opposite-sign field in the older outer-chart record.  We negate only
the single *argument* to an absolute-value inequality, not the derivative in the
differentiated Ernst square and not the geometric fields or the target current. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic SpinEnd EMClassification.PairedFlux
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
structure PhysicalPotGradSmallTiltAt (S:ActualPairSlot) (E X dΛ dp db da dj:V3) (Λ b η H:ℝ):Prop where
  high:1≤Λ
  lapse:Λ≤S.n
  small:0≤η ∧ η≤1/2
  square:Λ^2=S.p^2+b^2+S.a^2+S.j^2-1
  shear:sq3 X-S.n^2= -(Λ^2)
  differential:Λ • dΛ=S.p • dp+b • db+S.a • da+S.j • dj
  maxwell:dp=S.n • E-cross3 X S.magnetic ∧ db=(-S.n) • S.magnetic-cross3 X E ∧ da=(-S.n) • S.E₁+cross3 X S.B₁ ∧ dj=(-S.n) • S.B₁-cross3 X S.E₁
  shift:sq3 (S.n⁻¹ • X)≤η^2
  dpBound:sq3 (S.n⁻¹ • dp)≤H^2
  dbBound:sq3 (S.n⁻¹ • db)≤η^2
  daBound:sq3 (S.n⁻¹ • da)≤η^4
  djBound:sq3 (S.n⁻¹ • dj)≤η^4
  realPart:|S.a|≤H
  imagPart:|S.j|≤H
  rotation:|b/S.m|≤η

theorem physical_potgrad_pays_every_component
    (S:ActualPairSlot) (E X dp db da dj:V3) (Λ b η H sign:ℝ) (lp:1≤Λ) (ln:Λ≤S.n)
    (η₀:0≤η) (η₁:η≤1/2) (H₀:1≤H) (sg:|sign|≤1)
    (scalar:Λ^2=S.p^2+b^2+S.a^2+S.j^2-1) (clock:sq3 X-S.n^2= -(Λ^2))
    (rows:dp=S.n • E-cross3 X S.magnetic ∧ db=(-S.n) • S.magnetic-cross3 X E ∧
      da=(-S.n) • S.E₁+cross3 X S.B₁ ∧ dj=(-S.n) • S.B₁-cross3 X S.E₁)
    (Xb:sq3 (S.n⁻¹ • X)≤η^2) (pbound:sq3 (S.n⁻¹ • dp)≤H^2) (bbound:sq3 (S.n⁻¹ • db)≤η^2)
    (abound:sq3 (S.n⁻¹ • da)≤η^4) (jbound:sq3 (S.n⁻¹ • dj)≤η^4)
    (av:|S.a|≤H) (jv:|S.j|≤H) (br:|b/S.m|≤η):
    let V:=EStar S E b-(sign/2) • cross3 X S.c
    |Λ-S.p|≤9*(Λ*η^2)+(2*H^2+1)/Λ ∧ |Λ-S.n|≤9*(Λ*η^2) ∧
    ∀i:Ix3,|((b/Λ) • db) i|≤9*(Λ*η^2) ∧ |((S.a/Λ) • da) i|≤3*H*(Λ*η^2) ∧
      |((S.j/Λ) • dj) i|≤3*H*(Λ*η^2) ∧ |(Λ • (V-S.n⁻¹ • dp)) i|≤32*H*(Λ*η^2):=by
  have invrow : -da=S.n • S.E₁-cross3 X S.B₁ := by
    rw [rows.2.2.1,neg_add,neg_smul,neg_neg,sub_eq_add_neg]
  have ab' : sq3 (S.n⁻¹ • -da)≤η^4 := by
    simpa only [smul_neg,sq3,dot3,Pi.neg_apply,neg_mul_neg] using abound
  have h:=actual_spin_the_real_signed_normalized_Maxwell_rows_pay_every_term_in_the_unscaled_lapse_differential
    S E X dp db (-da) dj Λ b η H sign lp ln η₀ η₁ H₀ sg scalar clock
    ⟨rows.1,rows.2.1,invrow,rows.2.2.2⟩ Xb pbound bbound ab' jbound av jv br
  simpa only [smul_neg,Pi.neg_apply,abs_neg] using h

theorem physical_potgrad_gives_each_signed_lapse_limit
    {Y:Type*} {f:Filter Y} (S:Y→ActualPairSlot) (E X dΛ dp db da dj:Y→V3) (Λ b η:Y→ℝ) (H:ℝ) (hH:1≤H)
    (far:Tendsto Λ f atTop) (err:Tendsto (fun z=>Λ z*(η z)^2) f (𝓝 0))
    (reg:∀ᶠz in f,PhysicalPotGradSmallTiltAt (S z) (E z) (X z) (dΛ z) (dp z) (db z) (da z) (dj z) (Λ z) (b z) (η z) H):
    ∀s:ℝ,|s|≤1→Tendsto (fun z=>Λ z • (EStar (S z) (E z) (b z)-(s/2) • cross3 (X z) (S z).c)-dΛ z) f (𝓝 0):=by
  intro s hs
  let V:=fun z=>EStar (S z) (E z) (b z)-(s/2) • cross3 (X z) (S z).c
  let u:=fun z=>Λ z*(η z)^2
  have uL:Tendsto u f (𝓝 0):=err
  have all:=reg.mono (fun z d=>physical_potgrad_pays_every_component (S z) (E z) (X z) (dp z) (db z) (da z) (dj z) (Λ z) (b z) (η z) H s d.high d.lapse d.small.1 d.small.2 hH hs d.square d.shear d.maxwell d.shift d.dpBound d.dbBound d.daBound d.djBound d.realPart d.imagPart d.rotation)
  have rate (k:ℝ):Tendsto (fun z=>k*u z) f (𝓝 0):=by simpa only [mul_zero] using uL.const_mul k
  have absLimit {a c:Y→ℝ} (est:∀ᶠz in f,|a z|≤c z) (cost:Tendsto c f (𝓝 0)):Tendsto a f (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr;simp only [sub_zero,Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cost (Eventually.of_forall (fun z=>abs_nonneg _)) est
  have Λinv:=tendsto_inv_atTop_zero.comp far
  have pb:Tendsto (fun z=>Λ z-(S z).p) f (𝓝 0):=by
    apply absLimit (all.mono (fun _ e=>e.1))
    have v:=(rate 9).add (Λinv.const_mul (2*H^2+1))
    simpa only [mul_zero,add_zero,div_eq_mul_inv,Function.comp_apply] using v
  have nb:Tendsto (fun z=>Λ z-(S z).n) f (𝓝 0):=absLimit (all.mono (fun _ e=>e.2.1)) (rate 9)
  have nf:Tendsto (fun z=>(S z).n) f atTop:=by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [far.eventually_ge_atTop t,reg] with z hz h;exact hz.trans h.lapse
  have ratio:Tendsto (fun z=>Λ z/(S z).n) f (𝓝 1):=by
    have v:=((nb.mul (tendsto_inv_atTop_zero.comp nf)).add_const (1:ℝ))
    rw [zero_mul,zero_add] at v
    apply v.congr'
    filter_upwards [reg] with z hz
    have np:0<(S z).n:=(lt_of_lt_of_le zero_lt_one hz.high).trans_le hz.lapse
    change (Λ z-(S z).n)*(S z).n⁻¹+1=Λ z/(S z).n
    field_simp;ring
  apply actual_outer_same_lambda_derivative_rate_erases_signed_error Λ (fun z=>(S z).n) (fun z=>(S z).p) b (fun z=>(S z).a) (fun z=>(S z).j) dΛ dp db da dj V
    (reg.mono (fun z h=>let v:=zero_lt_one.trans_le h.high;⟨v,v.trans_le h.lapse,h.differential⟩)) ratio pb nb ⟨H^2,sq_nonneg _,reg.mono (fun _ h=>h.dpBound)⟩
  · exact actual_spin_real_vector_goes_to_zero_from_its_true_finite_frame_components _ _ (rate 9) (fun i=>all.mono (fun _ e=>(e.2.2 i).1))
  · exact actual_spin_real_vector_goes_to_zero_from_its_true_finite_frame_components _ _ (rate (3*H)) (fun i=>all.mono (fun _ e=>(e.2.2 i).2.1))
  · exact actual_spin_real_vector_goes_to_zero_from_its_true_finite_frame_components _ _ (rate (3*H)) (fun i=>all.mono (fun _ e=>(e.2.2 i).2.2.1))
  · exact actual_spin_real_vector_goes_to_zero_from_its_true_finite_frame_components _ _ (rate (32*H)) (fun i=>all.mono (fun _ e=>(e.2.2 i).2.2.2))

theorem physical_potgrad_gives_the_two_switched_outer_fluxes
    {Y:Type*} {F:Filter Y} (s:Y→ActualPairSlot) (e X dΛ dp db da dj ν:Y→V3)
    (Λ b η v w:Y→ℝ) (H:ℝ) (hH:1≤H)
    (far:Tendsto Λ F atTop) (rate:Tendsto (fun y=>Λ y*(η y)^2) F (𝓝 0))
    (raw:∀ᶠy in F,PhysicalPotGradSmallTiltAt (s y) (e y) (X y)
      (dΛ y) (dp y) (db y) (da y) (dj y) (Λ y) (b y) (η y) H)
    (vErr:Tendsto (fun y=>(v y)^2-Λ y) F (𝓝 0))
    (wErr:Tendsto (fun y=>(w y)^2) F (𝓝 0))
    (unit:∀ᶠy in F,sq3 (ν y)=1) :
    (∀ᶠy in F,(s y).t*((v y)^2+(w y)^2)≤(v y)^2-(w y)^2) ∧
    Tendsto (fun y=> testCurrent (s y) (e y) (X y) (b y) (v y) (w y)-
      (2:ℝ) • dΛ y) F (𝓝 0) ∧
    Tendsto (fun y=>dot3 (ν y) (testCurrent (s y) (e y) (X y) (b y) (v y) (w y))-
      2*dot3 (ν y) (dΛ y)) F (𝓝 0) := by
  let V:=fun k:ℝ=>fun y:Y=>EStar (s y) (e y) (b y)-(k/2) • cross3 (X y) (s y).c
  have NN:0≤H:=zero_le_one.trans hH
  have base:=physical_potgrad_gives_each_signed_lapse_limit
    s e X dΛ dp db da dj Λ b η H hH far rate raw 1 (by norm_num)
  have bound (k:ℝ) (sign:|k|≤1) (i:Ix3) :
      ∀ᶠy in F,|V k y i|≤33*H := by
    filter_upwards [raw,rate.eventually_lt_const (by norm_num : (0:ℝ)<1)] with y r ηsum
    have a := physical_potgrad_pays_every_component
      (s y) (e y) (X y) (dp y) (db y) (da y) (dj y) (Λ y) (b y) (η y) H k
      r.high r.lapse r.small.1 r.small.2 hH sign r.square r.shear r.maxwell r.shift
      r.dpBound r.dbBound r.daBound r.djBound r.realPart r.imagPart r.rotation
    have d:|(Λ y)*((V k y) i-((s y).n⁻¹ • dp y) i)|≤32*H*((Λ y)*(η y)^2) := (a.2.2 i).2.2.2
    have plus : 0<Λ y:=zero_lt_one.trans_le r.high
    rw [abs_mul,abs_of_pos plus] at d
    have split :
        |(V k y) i-((s y).n⁻¹ • dp y) i|≤32*H := calc
      _=1*|(V k y) i-((s y).n⁻¹ • dp y) i| := (one_mul _).symm
      _≤Λ y*|(V k y) i-((s y).n⁻¹ • dp y) i| := mul_le_mul_of_nonneg_right r.high (abs_nonneg _)
      _≤32*H*((Λ y)*(η y)^2) := d
      _≤32*H := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ηsum.le (mul_nonneg (by norm_num) NN)
    have dpSq:|((s y).n⁻¹ • dp y) i|^2≤H^2 := by
      simpa only [sq_abs] using (actual_outer_sq3_component_le ((s y).n⁻¹ • dp y) i).trans r.dpBound
    have ds:= (sq_le_sq₀ (abs_nonneg _) NN).mp dpSq
    have tri:=abs_add_le ((V k y) i-((s y).n⁻¹ • dp y) i) (((s y).n⁻¹ • dp y) i)
    rw [sub_add_cancel] at tri
    linarith only [tri,ds,split]
  have cost (a:Y→ℝ) (za:Tendsto a F (𝓝 0)) (k:ℝ) (sg:|k|≤1) :
      Tendsto (fun y=>a y • V k y) F (𝓝 0) := by
    have lim:Tendsto (fun y=>|a y| *(33*H)) F (𝓝 0):=by
      simpa only [abs_zero,zero_mul] using za.abs.mul_const (33*H)
    apply actual_spin_real_vector_goes_to_zero_from_its_true_finite_frame_components _ _ lim
    intro i
    filter_upwards [bound k sg i] with y hy
    change |a y*V k y i|≤_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have branch : ∀ᶠy in F,(s y).t*((v y)^2+(w y)^2)≤(v y)^2-(w y)^2 := by
    filter_upwards [far.eventually_ge_atTop 12,vErr.eventually_const_le (by norm_num : (-1:ℝ)<0),
      wErr.eventually_le_const (by norm_num : (0:ℝ)<1)] with y y1 y2 y3
    have t:=(actual_physical_slot_threshold_below_one (s y)).2
    have z:=mul_le_mul_of_nonneg_right t (add_nonneg (sq_nonneg (v y)) (sq_nonneg (w y)))
    linarith only [z,y1,y2,y3]
  have v0:=cost _ vErr 1 (by norm_num)
  have w0:=cost _ wErr (-1) (by norm_num)
  have h : Tendsto (fun y=>(2:ℝ) • ((((v y)^2-Λ y) • V 1 y + (Λ y • V 1 y-dΛ y))-
      (w y)^2 • V (-1) y)) F (𝓝 0) := by
    simpa only [add_zero,sub_zero,smul_zero] using (v0.add base |>.sub w0).const_smul (2:ℝ)
  have all : Tendsto (fun y=>testCurrent (s y) (e y) (X y) (b y) (v y) (w y)-(2:ℝ) • dΛ y) F (𝓝 0) := by
    apply h.congr'
    filter_upwards [branch] with y hy
    funext i
    simp only [testCurrent,max_eq_left hy,V,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply]
    ring
  have norm:∀ᶠy in F,sq3 (ν y)≤(1:ℝ)^2 := unit.mono (fun _ a=>by rw [a];norm_num)
  have contracted:=actual_spin_any_bounded_true_normal_covector_contracts_a_vanishing_unscaled_native_vector_to_zero
    ν _ 1 zero_le_one norm all
  refine ⟨branch,all,contracted.congr (fun y=>?_)⟩
  simp [dot3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring


#print axioms physical_potgrad_pays_every_component
#print axioms physical_potgrad_gives_the_two_switched_outer_fluxes
end
end EMClassification.Tod3.C30RSeatFlux
