import C30RSeatSpin.OriginalPhysicalTheTrueOpticalSlopeFactorDoesNotCostAThirdHeightDerivativeInTheActualInducedCurvatureR3
import C30RTod5TheTrueScaledAmbientRowsAndItsOwnThirdHeightJetPayTheEntireSameInducedScalarCurvatureR3

/-! Complete the optical square in the actual fixed-alpha time writer.
Once that literal time leg has its strictly negative physical margin,
its graph scalar requires only the two height jets. The coefficients
are derived from the same ambient written metric, not another gauge
or a replacement final graph. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix SpinClifford Tod4 ChartCovariance RestHarmonic
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

private abbrev D (i : Ix3) (f : SpaceModel→ℝ) (x : SpaceModel) := normCutSpatialPartial f x i
private abbrev D₂ (j i : Ix3) (f : SpaceModel→ℝ) (x : SpaceModel) := D j (D i f) x
private abbrev Jet (O : Set SpaceModel) (f : SpaceModel→ℝ) (L : ℝ) : Prop :=
  ∀ x∈O,|f x|≤L ∧ ∀ i,|D i f x|≤L ∧ ∀ j,|D₂ j i f x|≤L

private theorem D_cong {O : Set SpaceModel} (Oo : IsOpen O) {f g : SpaceModel→ℝ}
    (eq : EqOn f g O) (x : SpaceModel) (hx : x∈O) (i : Ix3) : D i f x=D i g x := by
  have ev : f=ᶠ[𝓝 x]g := (Oo.eventually_mem hx).mono (fun y hy=>eq hy)
  exact congrArg (fun A : SpaceModel→L[ℝ]ℝ=>A (endUnitAxis i))
    (ev.fderiv_eq (𝕜:=ℝ))

private theorem D₂_cong {O : Set SpaceModel} (Oo : IsOpen O) {f g : SpaceModel→ℝ}
    (eq : EqOn f g O) (x : SpaceModel) (hx : x∈O) (j i : Ix3) : D₂ j i f x=D₂ j i g x :=
  D_cong Oo (fun y hy=>D_cong Oo eq y hy i) x hx j

private theorem D_add (i : Ix3) (f g : SpaceModel→ℝ) (x : SpaceModel)
    (fD : DifferentiableAt ℝ f x) (gD : DifferentiableAt ℝ g x) :
    D i (fun y=>f y+g y) x=D i f x+D i g x := by
  change fderiv ℝ (f+g) x (endUnitAxis i)=_
  rw [(fD.hasFDerivAt.add gD.hasFDerivAt).fderiv,_root_.add_apply] <;> rfl

private theorem D_neg (i : Ix3) (f : SpaceModel→ℝ) (x : SpaceModel)
    (fD : DifferentiableAt ℝ f x) :
    D i (fun y=> -f y) x= -(D i f x) := by
  change fderiv ℝ (-f) x (endUnitAxis i)=_
  rw [fD.hasFDerivAt.neg.fderiv,_root_.neg_apply] <;> rfl

private theorem D_mul (i : Ix3) (f g : SpaceModel→ℝ) (x : SpaceModel)
    (fD : DifferentiableAt ℝ f x) (gD : DifferentiableAt ℝ g x) :
    D i (fun y=>f y*g y) x=D i f x*g x+f x*D i g x :=
  rest_actual_coordinate_direction_product f g x (endUnitAxis i) fD gD

private theorem D_base {O : Set SpaceModel} (oo : IsOpen O) {f : SpaceModel→ℝ}
    (fS : ContDiffOn ℝ ∞ f O) {x : SpaceModel} (hx : x∈O) : DifferentiableAt ℝ f x :=
  (fS.contDiffAt (oo.mem_nhds hx)).differentiableAt (by simp)

private theorem D_smooth {O : Set SpaceModel} (oo : IsOpen O) {f : SpaceModel→ℝ}
    (fS : ContDiffOn ℝ ∞ f O) (i : Ix3) : ContDiffOn ℝ ∞ (D i f) O :=
  rest_actual_axis_ContDiffOn_all O oo f fS i

private theorem D₂_mul {O : Set SpaceModel} (oo : IsOpen O) (f g : SpaceModel→ℝ)
    (fS : ContDiffOn ℝ ∞ f O) (gS : ContDiffOn ℝ ∞ g O)
    {x : SpaceModel} (hx : x∈O) (j i : Ix3) :
    D₂ j i (fun y=>f y*g y) x =
      (D₂ j i f x*g x+D i f x*D j g x)+(D j f x*D i g x+f x*D₂ j i g x) := by
  have e : EqOn (D i (fun y=>f y*g y)) (fun y=>D i f y*g y+f y*D i g y) O :=
    fun y hy=> D_mul i f g y (D_base oo fS hy) (D_base oo gS hy)
  let fI := D_smooth oo fS i
  let gI := D_smooth oo gS i
  change D j (D i (fun y=>f y*g y)) x=_
  rw [D_cong oo e x hx j,
    D_add _ _ _ _ (D_base oo (fI.mul gS) hx) (D_base oo (fS.mul gI) hx),
    D_mul _ _ _ _ (D_base oo fI hx) (D_base oo gS hx),
    D_mul _ _ _ _ (D_base oo fS hx) (D_base oo gI hx)]

private theorem Jet_add {O : Set SpaceModel} (oo : IsOpen O) {f g : SpaceModel→ℝ} {A B : ℝ}
    (fS : ContDiffOn ℝ ∞ f O) (gS : ContDiffOn ℝ ∞ g O) (fa : Jet O f A) (gb : Jet O g B) :
    Jet O (fun y=>f y+g y) (A+B) := by
  intro x hx
  refine ⟨(abs_add_le _ _).trans (add_le_add (fa x hx).1 (gb x hx).1),?_⟩
  intro i
  refine ⟨?_,?_⟩
  · rw [D_add i f g x (D_base oo fS hx) (D_base oo gS hx)]
    exact (abs_add_le _ _).trans (add_le_add ((fa x hx).2 i).1 ((gb x hx).2 i).1)
  · intro j
    have e : EqOn (D i (fun y=>f y+g y)) (fun y=>D i f y+D i g y) O :=
      fun y hy=>D_add i f g y (D_base oo fS hy) (D_base oo gS hy)
    change |D j (D i (fun y=>f y+g y)) x|≤_
    rw [D_cong oo e x hx j,
      D_add _ _ _ _ (D_base oo (D_smooth oo fS i) hx) (D_base oo (D_smooth oo gS i) hx)]
    exact (abs_add_le _ _).trans (add_le_add (((fa x hx).2 i).2 j) (((gb x hx).2 i).2 j))

private theorem Jet_neg {O : Set SpaceModel} (oo : IsOpen O) {f : SpaceModel→ℝ} {A : ℝ}
    (fS : ContDiffOn ℝ ∞ f O) (fa : Jet O f A) : Jet O (fun y=> -f y) A := by
  intro x hx
  refine ⟨by simpa only [abs_neg] using (fa x hx).1,?_⟩
  intro i
  refine ⟨?_,?_⟩
  · rw [D_neg i f x (D_base oo fS hx),abs_neg]
    exact ((fa x hx).2 i).1
  · intro j
    have e : EqOn (D i (fun y=> -f y)) (fun y=> -(D i f y)) O :=
      fun y hy=>D_neg i f y (D_base oo fS hy)
    change |D j (D i (fun y=> -f y)) x|≤_
    rw [D_cong oo e x hx j,D_neg _ _ _ (D_base oo (D_smooth oo fS i) hx),abs_neg]
    exact ((fa x hx).2 i).2 j

private theorem pair_price {a b A B : ℝ} (ha : |a|≤A) (hb : |b|≤B) (A0 : 0≤A) :
    |a*b|≤A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) A0

private theorem Jet_mul {O : Set SpaceModel} (oo : IsOpen O) {f g : SpaceModel→ℝ} {A B : ℝ}
    (A0 : 0≤A) (B0 : 0≤B)
    (fS : ContDiffOn ℝ ∞ f O) (gS : ContDiffOn ℝ ∞ g O) (fa : Jet O f A) (gb : Jet O g B) :
    Jet O (fun y=>f y*g y) (4*A*B) := by
  intro x hx
  have AB : 0≤A*B := mul_nonneg A0 B0
  refine ⟨(pair_price (fa x hx).1 (gb x hx).1 A0).trans (by nlinarith only [AB]),?_⟩
  intro i
  refine ⟨?_,?_⟩
  · rw [D_mul i f g x (D_base oo fS hx) (D_base oo gS hx)]
    have a := pair_price ((fa x hx).2 i).1 (gb x hx).1 A0
    have b := pair_price (fa x hx).1 ((gb x hx).2 i).1 A0
    exact ((abs_add_le _ _).trans (add_le_add a b)).trans (by nlinarith only [AB])
  · intro j
    rw [D₂_mul oo f g fS gS hx]
    have a := pair_price (((fa x hx).2 i).2 j) (gb x hx).1 A0
    have b := pair_price ((fa x hx).2 i).1 ((gb x hx).2 j).1 A0
    have c := pair_price ((fa x hx).2 j).1 ((gb x hx).2 i).1 A0
    have d := pair_price (fa x hx).1 (((gb x hx).2 i).2 j) A0
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a b))
      ((abs_add_le _ _).trans (add_le_add c d)))).trans_eq (by ring)

private def opticalTimeNormScale (δ K : ℝ) := 1+K+δ⁻¹+(Real.sqrt δ)⁻¹

private theorem the_two_actual_time_square_root_and_reciprocal_jets_have_one_price
    {O : Set SpaceModel} (oo : IsOpen O) (u : SpaceModel→ℝ) (δ K : ℝ)
    (δp : 0<δ) (K0 : 0≤K)
    (us : ContDiffOn ℝ ∞ u O) (uJ : Jet O u K) (up : ∀x∈O,δ≤u x) :
    let r := fun x=> (u x)⁻¹
    let c := fun x=>Real.sqrt (u x)
    let J := opticalTimeNormScale δ K
    ContDiffOn ℝ ∞ r O ∧ ContDiffOn ℝ ∞ c O ∧ Jet O r (3*J^5) ∧ Jet O c (3*J^5) := by
  intro r c J
  have pos (x : SpaceModel) (hx : x∈O) : 0<u x := δp.trans_le (up x hx)
  have sδ : 0<Real.sqrt δ := Real.sqrt_pos.2 δp
  have J1 : 1≤J := by
    dsimp only [J,opticalTimeNormScale]
    linarith only [K0,(inv_pos.mpr δp).le,(inv_pos.mpr sδ).le]
  have J0 := zero_le_one.trans J1
  have KJ : K≤J := by
    dsimp only [J,opticalTimeNormScale]
    linarith only [(inv_pos.mpr δp).le,(inv_pos.mpr sδ).le]
  have sKJ : 1+K≤J := by
    dsimp only [J,opticalTimeNormScale]
    linarith only [(inv_pos.mpr δp).le,(inv_pos.mpr sδ).le]
  have δJ : δ⁻¹≤J := by
    dsimp only [J,opticalTimeNormScale]
    linarith only [K0,(inv_pos.mpr sδ).le]
  have sδJ : (Real.sqrt δ)⁻¹≤J := by
    dsimp only [J,opticalTimeNormScale]
    linarith only [K0,(inv_pos.mpr δp).le]
  have rs : ContDiffOn ℝ ∞ r O := us.inv fun x hx=>(pos x hx).ne'
  have cs : ContDiffOn ℝ ∞ c O := us.sqrt fun x hx=>(pos x hx).ne'
  have cpos (x : SpaceModel) (hx : x∈O) : 0<c x := Real.sqrt_pos.2 (pos x hx)
  have rv (x : SpaceModel) (hx : x∈O) : |r x|≤J := by
    rw [abs_of_pos (inv_pos.mpr (pos x hx))]
    exact (by simpa only [r,one_div] using one_div_le_one_div_of_le δp (up x hx) : r x≤δ⁻¹).trans δJ
  have ceq : EqOn (fun x=>c x*c x) u O :=
    fun x hx=>Real.mul_self_sqrt (pos x hx).le
  have re : EqOn (fun x=>r x*u x) (fun _=>1) O :=
    fun x hx=>inv_mul_cancel₀ (pos x hx).ne'
  have cv (x : SpaceModel) (hx : x∈O) : |c x|≤J := by
    rw [abs_of_pos (cpos x hx)]
    have q : c x*c x≤K := (ceq hx).trans_le ((le_abs_self _).trans (uJ x hx).1)
    exact (by nlinarith only [q,sq_nonneg (c x-1),K0] : c x≤1+K).trans sKJ
  have sInv (x : SpaceModel) (hx : x∈O) : (2*c x)⁻¹≤J := by
    have hc : Real.sqrt δ≤2*c x := by
      have e := Real.sqrt_le_sqrt (up x hx)
      change Real.sqrt δ≤c x at e
      linarith only [e,(cpos x hx).le]
    exact (by simpa only [one_div] using one_div_le_one_div_of_le sδ hc :
      (2*c x)⁻¹≤(Real.sqrt δ)⁻¹).trans sδJ
  have dr (x : SpaceModel) (hx : x∈O) (i : Ix3) : |D i r x|≤J^3 := by
    have e := D_cong oo re x hx i
    rw [D_mul i r u x (D_base oo rs hx) (D_base oo us hx)] at e
    have z : D i (fun _ : SpaceModel=>(1:ℝ)) x=0 := by simp [normCutSpatialPartial]
    rw [z] at e
    have h : D i r x= -(r x*D i u x)/u x :=
      (eq_div_iff (pos x hx).ne').2 (by linarith only [e])
    rw [h,abs_div,abs_neg,abs_of_pos (pos x hx),div_eq_mul_inv]
    have hi : (u x)⁻¹≤J := by simpa only [r,abs_of_pos (inv_pos.mpr (pos x hx))] using rv x hx
    exact (mul_le_mul (pair_price (rv x hx) (((uJ x hx).2 i).1.trans KJ) J0)
      hi (inv_pos.mpr (pos x hx)).le (mul_nonneg J0 J0)).trans_eq (by ring)
  have dc (x : SpaceModel) (hx : x∈O) (i : Ix3) : |D i c x|≤J^2 := by
    have e := D_cong oo ceq x hx i
    rw [D_mul i c c x (D_base oo cs hx) (D_base oo cs hx)] at e
    have h : D i c x= D i u x/(2*c x) :=
      (eq_div_iff (mul_pos (by norm_num) (cpos x hx)).ne').2 (by nlinarith only [e])
    rw [h,abs_div,abs_of_pos (mul_pos (by norm_num) (cpos x hx)),div_eq_mul_inv]
    exact (mul_le_mul (((uJ x hx).2 i).1.trans KJ) (sInv x hx) (by positivity) J0).trans_eq (by ring)
  have J35 : J^3≤J^5 := pow_le_pow_right₀ J1 (by norm_num)
  have J25 : J^2≤J^5 := pow_le_pow_right₀ J1 (by norm_num)
  have J15 : J≤J^5 := by simpa only [pow_one] using
    (pow_le_pow_right₀ J1 (show (1:ℕ)≤5 by norm_num) : J^1≤J^5)
  refine ⟨rs,cs,?_,?_⟩
  · intro x hx
    refine ⟨(rv x hx).trans (by linarith only [J15,show 0≤J^5 by positivity]),?_⟩
    intro i
    refine ⟨(dr x hx i).trans (by linarith only [J35,show 0≤J^5 by positivity]),?_⟩
    intro j
    have e := D₂_cong oo re x hx j i
    rw [D₂_mul oo r u rs us hx] at e
    have z : D₂ j i (fun _ : SpaceModel=>(1:ℝ)) x=0 := by
      have z0 : D i (fun _ : SpaceModel=>(1:ℝ))=(fun _=>0) := funext (fun y=>by simp [normCutSpatialPartial])
      change D j (D i (fun _ : SpaceModel=>(1:ℝ))) x=0
      rw [z0]; simp [normCutSpatialPartial]
    rw [z] at e
    let z₀ := D i r x*D j u x+(D j r x*D i u x+r x*D₂ j i u x)
    have h : D₂ j i r x= -z₀/u x :=
      (eq_div_iff (pos x hx).ne').2 (by dsimp only [z₀]; linarith only [e])
    have a := pair_price (dr x hx i) (((uJ x hx).2 j).1.trans KJ) (by positivity)
    have b := pair_price (dr x hx j) (((uJ x hx).2 i).1.trans KJ) (by positivity)
    have c := pair_price (rv x hx) (((uJ x hx).2 i).2 j |>.trans KJ) J0
    have p : |z₀|≤J^3*J+(J^3*J+J*J) :=
      (abs_add_le _ _).trans (add_le_add a ((abs_add_le _ _).trans (add_le_add b c)))
    rw [h,abs_div,abs_neg,abs_of_pos (pos x hx),div_eq_mul_inv]
    have invB : (u x)⁻¹≤J := by simpa only [r,abs_of_pos (inv_pos.mpr (pos x hx))] using rv x hx
    have B := mul_le_mul p invB (inv_pos.mpr (pos x hx)).le (by positivity)
    have q : J^3≤J^5 := J35
    nlinarith only [B,q]
  · intro x hx
    refine ⟨(cv x hx).trans (by linarith only [J15,show 0≤J^5 by positivity]),?_⟩
    intro i
    refine ⟨(dc x hx i).trans (by linarith only [J25,show 0≤J^5 by positivity]),?_⟩
    intro j
    have e := D₂_cong oo ceq x hx j i
    rw [D₂_mul oo c c cs cs hx] at e
    let z₀ := D₂ j i u x-(D i c x*D j c x+D j c x*D i c x)
    have h : D₂ j i c x= z₀/(2*c x) :=
      (eq_div_iff (mul_pos (by norm_num) (cpos x hx)).ne').2 (by dsimp only [z₀]; nlinarith only [e])
    have a := pair_price (dc x hx i) (dc x hx j) (by positivity)
    have b := pair_price (dc x hx j) (dc x hx i) (by positivity)
    have zB : |z₀|≤J+(J^2*J^2+J^2*J^2) :=
      (abs_sub _ _).trans (add_le_add (((uJ x hx).2 i).2 j |>.trans KJ) ((abs_add_le _ _).trans (add_le_add a b)))
    rw [h,abs_div,abs_of_pos (mul_pos (by norm_num) (cpos x hx)),div_eq_mul_inv]
    have B := mul_le_mul zB (sInv x hx) (inv_pos.mpr (mul_pos (by norm_num) (cpos x hx))).le (by positivity)
    nlinarith only [B,J25]

def actualFixedAlphaOpticalCurvatureTwoJetScale (δ K : ℝ) : ℝ :=
  let M := opticalTimeNormScale δ K
  let B := 3*M^5
  let A := K+16*K^2*B
  let Θ := 4*K*B
  let X := K+Θ
  1+K+B+A+Θ+X+2*B*X

theorem the_actual_fixed_alpha_corotating_graph_with_its_true_negative_time_leg_needs_only_two_height_jets_for_its_exact_induced_scalar
    (G : Cov2) (v : SpaceModel→ℝ) (O : Set SpaceModel) (oo : IsOpen O)
    (vs : ContDiffOn ℝ ∞ v O) (δ K : ℝ) (δp : 0<δ) (K0 : 0≤K) :
    let g := fun x=>G (actualGraphTiltedRepackImmersion v x)
    let h := c30rTod5NativeScaledInducedMetric G v
    (∀i j,ContDiffOn ℝ ∞ (fun y=>g y i j) O) →
    (∀x∈O,(g x).transpose=g x ∧ δ≤ -(g x 0 0)) →
    (∀x∈O,∀i j,|g x i j|≤K ∧ ∀k,|D k (fun y=>g y i j) x|≤K ∧
      ∀l,|D₂ l k (fun y=>g y i j) x|≤K) →
    (∀x∈O,∀i,|D i v x|≤K ∧ ∀j,|D₂ j i v x|≤K) →
    (∀ x∈O,∀w : Tangent,w≠0→0<spinPhysicalQuadratic (h x) w) →
    (∀ x∈O,∀i j,|((h x)⁻¹) i j|≤K) →
    ∀x∈O,|actualNativeFullScalarCurvature h x|≤
      actualPhysicalOpticalCurvatureTwoJetPrice (actualFixedAlphaOpticalCurvatureTwoJetScale δ K) := by
  intro g h gS gsym gJ vJ positive inverse
  let u := fun x=> -(g x 0 0)
  let r := fun x=>(u x)⁻¹
  let c := fun x=>Real.sqrt (u x)
  let Θ := fun (i : Ix3) (x : SpaceModel)=> -(g x 0 i.succ*r x)
  let X := fun (i : Ix3) (x : SpaceModel)=>D i v x+Θ i x
  let b := fun (i : Ix3) (x : SpaceModel)=>c x*X i x
  let a := fun (x : SpaceModel) (i j : Ix3)=>h x i j+b i x*b j x
  let a₀ := fun x (i j : Ix3)=>g x i.succ j.succ+(g x 0 i.succ*g x 0 j.succ)*r x
  let M := opticalTimeNormScale δ K
  let B := 3*M^5
  let P := K+16*K^2*B
  let T := 4*K*B
  let Q := K+T
  let W := actualFixedAlphaOpticalCurvatureTwoJetScale δ K
  have Ms : 0≤M := by dsimp only [M,opticalTimeNormScale]; positivity
  have B0 : 0≤B := by positivity
  have P0 : 0≤P := by positivity
  have T0 : 0≤T := by positivity
  have Q0 : 0≤Q := by positivity
  have WP : W=1+K+B+P+T+Q+2*B*Q := rfl
  have W0 : 0≤W := by rw [WP]; positivity
  have prices := the_two_actual_time_square_root_and_reciprocal_jets_have_one_price oo u δ K δp K0
    (gS 0 0).neg (Jet_neg oo (gS 0 0) (fun x hx=>gJ x hx 0 0)) (fun x hx=>(gsym x hx).2)
  have rs : ContDiffOn ℝ ∞ r O := prices.1
  have cs : ContDiffOn ℝ ∞ c O := prices.2.1
  have rr : Jet O r B := prices.2.2.1
  have cc : Jet O c B := prices.2.2.2
  have θs (i : Ix3) : ContDiffOn ℝ ∞ (Θ i) O := ((gS 0 i.succ).mul rs).neg
  have θj (i : Ix3) : Jet O (Θ i) T :=
    Jet_neg oo ((gS 0 i.succ).mul rs) (Jet_mul oo K0 B0 (gS 0 i.succ) rs (fun x hx=>gJ x hx 0 i.succ) rr)
  have aeq (i j : Ix3) : EqOn (fun x=>a x i j) (fun x=>a₀ x i j) O := by
    intro x hx
    have pu : 0<u x := δp.trans_le (gsym x hx).2
    have swap (i : Ix3) : g x i.succ 0=g x 0 i.succ :=
      congrFun (congrFun (gsym x hx).1 0) i.succ
    have c2 : c x*c x=u x := Real.mul_self_sqrt pu.le
    have time : g x 0 0= -(u x) := by dsimp only [u]; ring
    have cut : h x i j = g x i.succ j.succ+g x i.succ 0*D j v x+
        g x 0 j.succ*D i v x+g x 0 0*D i v x*D j v x :=
      c30rTod5_the_actual_sheared_graph_metric_has_the_same_original_four_physical_pullback_terms
        (g x) (fun i=>D i v x) i j
    change h x i j+(c x*(D i v x+ -(g x 0 i.succ*r x)))*(c x*(D j v x+ -(g x 0 j.succ*r x)))=_
    rw [mul_mul_mul_comm,c2,cut,swap,time]
    dsimp only [a₀,r]
    field_simp [pu.ne'] <;> ring
  have as₀ (i j : Ix3) : ContDiffOn ℝ ∞ (fun x=>a₀ x i j) O :=
    (gS i.succ j.succ).add (((gS 0 i.succ).mul (gS 0 j.succ)).mul rs)
  have as (i j : Ix3) : ContDiffOn ℝ ∞ (fun x=>a x i j) O := (as₀ i j).congr (aeq i j)
  have aa (i j : Ix3) : Jet O (fun x=>a x i j) P := by
    have z := Jet_add oo (gS i.succ j.succ) (((gS 0 i.succ).mul (gS 0 j.succ)).mul rs)
      (fun x hx=>gJ x hx i.succ j.succ)
      (Jet_mul oo (by positivity) B0 ((gS 0 i.succ).mul (gS 0 j.succ)) rs
        (Jet_mul oo K0 K0 (gS 0 i.succ) (gS 0 j.succ)
          (fun x hx=>gJ x hx 0 i.succ) (fun x hx=>gJ x hx 0 j.succ)) rr)
    have eq : K+4*(4*K*K)*B=P := by dsimp only [P]; ring
    rw [eq] at z
    intro x hx
    rw [aeq i j hx]
    refine ⟨(z x hx).1,?_⟩
    intro k
    rw [D_cong oo (aeq i j) x hx k]
    refine ⟨((z x hx).2 k).1,?_⟩
    intro l
    rw [D₂_cong oo (aeq i j) x hx l k]
    exact ((z x hx).2 k).2 l
  have Xs (i : Ix3) : ContDiffOn ℝ ∞ (X i) O := (D_smooth oo vs i).add (θs i)
  have Xj (x : SpaceModel) (hx : x∈O) (i : Ix3) :
      |X i x|≤Q ∧ ∀j,|D j (X i) x|≤Q := by
    refine ⟨(abs_add_le _ _).trans (add_le_add (vJ x hx i).1 ((θj i) x hx).1),?_⟩
    intro j
    change |D j (fun y=>D i v y+Θ i y) x|≤_
    rw [D_add _ _ _ _ (D_base oo (D_smooth oo vs i) hx) (D_base oo (θs i) hx)]
    exact (abs_add_le _ _).trans (add_le_add ((vJ x hx i).2 j) (((θj i) x hx).2 j).1)
  have hj : (fun y i j=>a y i j-b i y*b j y)=h := by
    funext y i j
    change h y i j+b i y*b j y-b i y*b j y=_
    ring
  have eqW : actualFixedAlphaOpticalCurvatureTwoJetScale δ K= W := rfl
  have Wb : B≤W := by rw [WP]; nlinarith only [K0,B0,P0,T0,Q0,mul_nonneg B0 Q0]
  have Wp : P≤W := by rw [WP]; nlinarith only [K0,B0,P0,T0,Q0,mul_nonneg B0 Q0]
  have Wt : T≤W := by rw [WP]; nlinarith only [K0,B0,P0,T0,Q0,mul_nonneg B0 Q0]
  have Wq : Q≤W := by rw [WP]; nlinarith only [K0,B0,P0,T0,Q0,mul_nonneg B0 Q0]
  have Wk : K≤W := by rw [WP]; nlinarith only [K0,B0,P0,T0,Q0,mul_nonneg B0 Q0]
  have Wx : 2*B*Q≤W := by rw [WP]; nlinarith only [K0,B0,P0,T0,Q0,mul_nonneg B0 Q0]
  have hsym (x : SpaceModel) (hx : x∈O) (i j : Ix3) : h x i j=h x j i := by
    let F := fun (i j : Ix3) =>
      g x i.succ j.succ+g x i.succ 0*D j v x+g x 0 j.succ*D i v x+g x 0 0*D i v x*D j v x
    have s (i j : Ix4) : g x i j=g x j i :=
      (congrFun (congrFun (gsym x hx).1 j) i)
    have read (i j : Ix3) : h x i j=F i j :=
      c30rTod5_the_actual_sheared_graph_metric_has_the_same_original_four_physical_pullback_terms (g x) (fun i=>D i v x) i j
    rw [read i j,read j i]
    dsimp only [F]
    rw [s i.succ j.succ,s i.succ 0,s j.succ 0]
    ring
  have price := the_same_actual_induced_optical_graph_with_its_original_nonconstant_slope_factor_pays_full_scalar_curvature_from_the_two_height_jets
    a (fun x i=>Θ i x) v c O oo as θs vs cs
  change (∀x∈O,∀i j,(fun y i j=>a y i j-b i y*b j y) x i j=
    (fun y i j=>a y i j-b i y*b j y) x j i) → _ at price
  rw [hj] at price
  refine price hsym positive W W0 (fun x hx i j=>(inverse x hx i j).trans Wk) ?_ ?_ ?_ ?_
  · intro x hx i j k
    exact ⟨(((aa i j) x hx).2 k).1.trans Wp,fun l=>(((aa i j) x hx).2 k).2 l |>.trans Wp⟩
  · intro x hx i
    change |b i x|≤W ∧ ∀j,|D j (b i) x|≤W
    have a := pair_price (cc x hx).1 (Xj x hx i).1 B0
    refine ⟨a.trans (by nlinarith only [Wx,mul_nonneg B0 Q0]),?_⟩
    intro j
    change |D j (fun y=>c y*X i y) x|≤W
    rw [D_mul _ _ _ _ (D_base oo cs hx) (D_base oo (Xs i) hx)]
    have m := pair_price ((cc x hx).2 j).1 (Xj x hx i).1 B0
    have n := pair_price (cc x hx).1 ((Xj x hx i).2 j) B0
    exact ((abs_add_le _ _).trans (add_le_add m n)).trans (by nlinarith only [Wx])
  · intro x hx
    exact ⟨(cc x hx).1.trans Wb,fun j=>⟨((cc x hx).2 j).1.trans Wb,fun l=>((cc x hx).2 j).2 l |>.trans Wb⟩⟩
  · intro x hx i
    change |X i x|≤W ∧ ∀j,|D j (X i) x|≤W ∧ ∀l,|D₂ l j (Θ i) x|≤W
    exact ⟨(Xj x hx i).1.trans Wq,fun j=>⟨((Xj x hx i).2 j).trans Wq,
      fun l=>((((θj i) x hx).2 j).2 l).trans Wt⟩⟩

#print axioms the_actual_fixed_alpha_corotating_graph_with_its_true_negative_time_leg_needs_only_two_height_jets_for_its_exact_induced_scalar
end
end EMClassification.Tod3.C30RSeatFlux
