import C30RSeatSpin.OriginalPhysicalTheTrueFixedAlphaGraphPaysAllThreeFinalTangentColumnsInItsOwnScaledSpacetimeWriterR2
import C30RSeatSpin.OriginalPhysicalTheSameScaledPrimitiveLimitsGiveTheActualUniformPositiveFinalHorizontalCylinderGramR3

/-! The three derivative columns used in the physical flux and metric
books are not auxiliary convergent data. In the fixed alpha chart the
same scaled graph uses the actual angular motion at time -y₀ v. If its
real scaled height and first jet converge uniformly to zero, its
physical phase derivative converges to the exact zero-time columns of
the original spatial model. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic C30RSeatEnds StationaryRicci ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)

def actualEndFixedAlphaRadius : W→L[ℝ]ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ Y).comp originalCylinderAxisCL.toContinuousLinearMap
def actualEndFixedAlphaDirection : W→L[ℝ]Y :=
  (ContinuousLinearMap.snd ℝ ℝ Y).comp originalCylinderAxisCL.toContinuousLinearMap

abbrev ActualEndFixedAlphaInputJet := W × (ℝ × (W→L[ℝ]ℝ))
local notation "J" => ActualEndFixedAlphaInputJet

private def actualEndFixedAlphaMoveArguments (p : J) : ℝ×Y :=
  (-(actualEndFixedAlphaRadius p.1*p.2.1),actualEndFixedAlphaDirection p.1)

def actualEndFixedAlphaPhaseJacobianColumns (B : (ℝ×Y)→Y) (p : J) : Ix3→E :=
  fun i=>
    let e := endUnitAxis i
    let r := actualEndFixedAlphaRadius
    let a := actualEndFixedAlphaDirection
    let v := p.2.1
    let V := p.2.2
    let δ := (-(r p.1*V e+v*r e),a e)
    originalChargedFixedAlphaPhaseLinear (V e,r e,fderiv ℝ B (actualEndFixedAlphaMoveArguments p) δ)

private theorem uniform_native_end_pair {X I P Z : Type*} [UniformSpace P] [UniformSpace Z]
    {K : Set X} {l : Filter I} {p : I→X→P} {q : I→X→Z} {p₀ : X→P} {q₀ : X→Z}
    (hp : TendstoUniformlyOn p p₀ l K) (hq : TendstoUniformlyOn q q₀ l K) :
    TendstoUniformlyOn (fun n x=>(p n x,q n x)) (fun x=>(p₀ x,q₀ x)) l K :=
  fun U hu=>tendsto_diag.eventually ((hp.prodMk hq) U hu)

private theorem actual_end_alpha_args_continuous : Continuous actualEndFixedAlphaMoveArguments :=
  (((actualEndFixedAlphaRadius.continuous.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).neg).prodMk
    (actualEndFixedAlphaDirection.continuous.comp continuous_fst)

private theorem actual_end_alpha_move_derivative_slots_continuous (B : (ℝ×Y)→Y)
    (O : Set (ℝ×Y)) (Oo : IsOpen O) (Bs : ContDiffOn ℝ ∞ B O) :
    let V : Set J := actualEndFixedAlphaMoveArguments ⁻¹' O
    ContinuousOn (actualEndFixedAlphaPhaseJacobianColumns B) V := by
  intro V
  have B₂ : ContDiffOn ℝ ∞ (fderiv ℝ B) O := Bs.fderiv_of_isOpen Oo (by simp)
  have DB : ContinuousOn (fun p : J=>fderiv ℝ B (actualEndFixedAlphaMoveArguments p)) V :=
    B₂.continuousOn.comp actual_end_alpha_args_continuous.continuousOn (fun _ h=>h)
  apply continuousOn_pi.2
  intro i
  let e := endUnitAxis i
  let r := actualEndFixedAlphaRadius
  let a := actualEndFixedAlphaDirection
  have vp : Continuous (fun p : J=>p.2.2 e) :=
    (continuous_snd.comp continuous_snd).clm_apply continuous_const
  have vt : Continuous (fun p : J=>p.2.1) := continuous_fst.comp continuous_snd
  have rt : Continuous (fun p : J=>r p.1) := r.continuous.comp continuous_fst
  have C : Continuous (fun p : J=>(-(r p.1*p.2.2 e+p.2.1*r e),a e)) :=
    (((rt.mul vp).add (vt.mul continuous_const)).neg).prodMk continuous_const
  exact originalChargedFixedAlphaPhaseLinear.continuous.comp_continuousOn
    (vp.continuousOn.prodMk (continuousOn_const.prodMk (DB.clm_apply C.continuousOn)))

private theorem actual_end_zero_time_phase_derivative_columns (B : (ℝ×Y)→Y)
    (O : Set (ℝ×Y)) (Oo : IsOpen O) (Bs : ContDiffOn ℝ ∞ B O)
    (y : W) (inO : (0,actualEndFixedAlphaDirection y)∈O)
    (zero : ∀a : Y,(0,a)∈O→B (0,a)=a) :
    ∀i : Ix3,actualEndFixedAlphaPhaseJacobianColumns B (y,0,0) i =
      originalChargedFixedAlphaPhaseLinear (0,originalCylinderAxisCL (endUnitAxis i)) := by
  let a := actualEndFixedAlphaDirection y
  let P : Y→L[ℝ](ℝ×Y) := (0:Y→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Y)
  have e : B ∘ P =ᶠ[𝓝 a] (id : Y→Y) := by
    have small : ∀ᶠ b in 𝓝 a,P b∈O := P.continuous.continuousAt.eventually (Oo.eventually_mem inO)
    exact small.mono (fun _ h=>zero _ h)
  have b' : DifferentiableAt ℝ B (P a) := ((Bs.contDiffAt (Oo.mem_nhds inO)).differentiableAt (by simp))
  have d : (fderiv ℝ B (P a)).comp P = ContinuousLinearMap.id ℝ Y := by
    rw [←(b'.hasFDerivAt.comp a P.hasFDerivAt).fderiv,e.fderiv_eq,(hasFDerivAt_id a).fderiv]
  intro i
  let x := endUnitAxis i
  have endread : fderiv ℝ B (P a) (P (actualEndFixedAlphaDirection x))=actualEndFixedAlphaDirection x :=
    congrArg (fun L : Y→L[ℝ]Y=>L (actualEndFixedAlphaDirection x)) d
  unfold actualEndFixedAlphaPhaseJacobianColumns
  simp only [actualEndFixedAlphaMoveArguments,_root_.zero_apply,zero_mul,mul_zero,add_zero,neg_zero]
  change originalChargedFixedAlphaPhaseLinear (0,actualEndFixedAlphaRadius x,
    fderiv ℝ B (P a) (P (actualEndFixedAlphaDirection x)))=_
  rw [endread]
  rfl

private theorem actual_end_written_phase_derivative_equals_its_fixed_alpha_column_function
    (B : (ℝ×Y)→Y) (v : W→ℝ) (y : W)
    (dv : DifferentiableAt ℝ v y)
    (db : DifferentiableAt ℝ B (actualEndFixedAlphaMoveArguments (y,v y,fderiv ℝ v y))) :
    let s : W→E := fun x=>originalChargedFixedAlphaPhaseLinear (v x,actualEndFixedAlphaRadius x,
      B (-(actualEndFixedAlphaRadius x*v x),actualEndFixedAlphaDirection x))
    DifferentiableAt ℝ s y ∧ ∀i : Ix3,(fderiv ℝ s y) (endUnitAxis i)=
      actualEndFixedAlphaPhaseJacobianColumns B (y,v y,fderiv ℝ v y) i := by
  intro s
  let r := actualEndFixedAlphaRadius
  let a := actualEndFixedAlphaDirection
  let V := fderiv ℝ v y
  let c : W→(ℝ×Y) := fun x=>(-(r x*v x),a x)
  let dc := (-(r y • V+v y • r)).prod a
  have cf : HasFDerivAt c dc y := (r.hasFDerivAt.mul dv.hasFDerivAt).neg.prodMk a.hasFDerivAt
  have bf : HasFDerivAt (B ∘ c) ((fderiv ℝ B (c y)).comp dc) y := db.hasFDerivAt.comp y cf
  have pf := dv.hasFDerivAt.prodMk (r.hasFDerivAt.prodMk bf)
  have hs : HasFDerivAt s (originalChargedFixedAlphaPhaseLinear.comp (V.prod (r.prod ((fderiv ℝ B (c y)).comp dc)))) y :=
    originalChargedFixedAlphaPhaseLinear.hasFDerivAt.comp y pf
  refine ⟨hs.differentiableAt,fun i=>?_⟩
  rw [hs.fderiv]
  simp only [actualEndFixedAlphaPhaseJacobianColumns,actualEndFixedAlphaMoveArguments,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply]
  rfl

theorem the_same_fixed_alpha_scaled_height_and_native_first_jet_give_the_true_uniform_zero_time_spatial_column_limit_on_the_original_compact_annulus
    {I : Type*} (l : Filter I) (K : Set W) (Kc : IsCompact K)
    (B : (ℝ×Y)→Y) (O : Set (ℝ×Y)) (Oo : IsOpen O) (Bs : ContDiffOn ℝ ∞ B O)
    (zero : ∀a : Y,(0,a)∈O→B (0,a)=a) (inner : ∀x∈K,(0,actualEndFixedAlphaDirection x)∈O)
    (v : I→W→ℝ) (ds : ∀ᶠ n in l,∀x∈K,DifferentiableAt ℝ (v n) x)
    (vc : TendstoUniformlyOn v (fun _=>0) l K)
    (fc : TendstoUniformlyOn (fun n=>fderiv ℝ (v n)) (fun _=>0) l K) :
    let s := fun n (x : W)=>originalChargedFixedAlphaPhaseLinear (v n x,actualEndFixedAlphaRadius x,
      B (-(actualEndFixedAlphaRadius x*v n x),actualEndFixedAlphaDirection x))
    let J₀ := fun i : Ix3=>originalChargedFixedAlphaPhaseLinear (0,originalCylinderAxisCL (endUnitAxis i))
    TendstoUniformlyOn (fun n x i=>fderiv ℝ (s n) x (endUnitAxis i)) (fun _=>J₀) l K := by
  intro s J₀
  let p : I→W→J := fun n x=>(x,v n x,fderiv ℝ (v n) x)
  let p₀ : W→J := fun x=>(x,0,0)
  let V := actualEndFixedAlphaMoveArguments ⁻¹' O
  have Vo : IsOpen V := Oo.preimage actual_end_alpha_args_continuous
  have C : ContinuousOn p₀ K := (continuous_id.prodMk continuous_const).continuousOn
  have ci : MapsTo p₀ K V := by
    intro x hx
    change (-(actualEndFixedAlphaRadius x*0),actualEndFixedAlphaDirection x)∈O
    simpa only [mul_zero,neg_zero] using inner x hx
  have lc : TendstoUniformlyOn (fun _ : I=>(id : W→W)) id l K :=
    fun _ hu=>Filter.Eventually.of_forall (fun _ _ _=>refl_mem_uniformity hu)
  have pconv : TendstoUniformlyOn p p₀ l K := uniform_native_end_pair lc (uniform_native_end_pair vc fc)
  have ec := the_same_compact_limit_transports_uniformly_through_its_open_continuous_physical_read K Kc l p p₀ C pconv V Vo ci
    (actualEndFixedAlphaPhaseJacobianColumns B) (actual_end_alpha_move_derivative_slots_continuous B O Oo Bs)
  obtain ⟨U,Uu,_,near⟩ := lebesgue_number_of_compact_open (Kc.image_of_continuousOn C) Vo (by
    rintro _ ⟨x,hx,rfl⟩; exact ci hx)
  have hV : ∀ᶠ n in l,∀x∈K,p n x∈V := by
    filter_upwards [pconv U Uu] with n hn
    intro x hx
    exact near (p₀ x) ⟨x,hx,rfl⟩ (hn x hx)
  intro Uu hU
  filter_upwards [ec Uu hU,hV,ds] with n h hv hd
  intro x hx
  have db : DifferentiableAt ℝ B (actualEndFixedAlphaMoveArguments (p n x)) :=
    ((Bs.contDiffAt (Oo.mem_nhds (hv x hx))).differentiableAt (by simp))
  have eq : (fun i=>fderiv ℝ (s n) x (endUnitAxis i))=actualEndFixedAlphaPhaseJacobianColumns B (p n x) :=
    funext (actual_end_written_phase_derivative_equals_its_fixed_alpha_column_function B (v n) x (hd x hx) db).2
  have eq₀ : J₀=actualEndFixedAlphaPhaseJacobianColumns B (p₀ x) :=
    (funext (actual_end_zero_time_phase_derivative_columns B O Oo Bs x (inner x hx) zero)).symm
  rw [eq,eq₀]
  exact h x hx

theorem the_real_corotating_motion_in_one_fixed_original_angular_chart_has_a_smooth_open_native_recut_and_its_zero_time_is_identity
    {C : Type*} [TopologicalSpace C] [ChartedSpace Y C] [IsManifold PC ∞ C]
    (i : C) (Φ : C×ℝ→C)
    (smooth : ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
    (zero : ∀a,Φ (a,0)=a) :
    let e := chartAt Y i
    let B := fun p : ℝ×Y=>e (Φ (e.symm p.2,p.1))
    ∃O : Set (ℝ×Y),IsOpen O ∧ ContDiffOn ℝ ∞ B O ∧
      (∀a,(0,a)∈O ↔ a∈e.target) ∧ ∀a : Y,(0,a)∈O→B (0,a)=a := by
  intro e B
  let V : Set (ℝ×Y) := Prod.snd ⁻¹' e.target
  let A := fun p : ℝ×Y=>Φ (e.symm p.2,p.1)
  let O := V∩A ⁻¹' e.source
  let M := RModel.prod PC
  have Vs : IsOpen V := e.open_target.preimage continuous_snd
  have chi : ContMDiffOn M PC ∞ (fun p : ℝ×Y=>e.symm p.2) V :=
    (contMDiffOn_chart_symm (I:=PC) (x:=i)).comp contMDiff_snd.contMDiffOn (fun _ h=>h)
  have As : ContMDiffOn M PC ∞ A V := smooth.comp_contMDiffOn (chi.prodMk contMDiff_fst.contMDiffOn)
  have Oo : IsOpen O := As.continuousOn.isOpen_inter_preimage Vs e.open_source
  have bs : ContMDiffOn M PC ∞ B O :=
    (contMDiffOn_chart (I:=PC) (x:=i)).comp (As.mono inter_subset_left) (fun _ h=>h.2)
  have ez (a : Y) : (0,a)∈O ↔ a∈e.target := by
    change a∈e.target ∧ Φ (e.symm a,0)∈e.source ↔ _
    rw [zero]
    exact ⟨And.left,fun h=>⟨h,e.map_target h⟩⟩
  have bself : ContMDiffOn 𝓘(ℝ,ℝ×Y) PC ∞ B O := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact bs
  refine ⟨O,Oo,contMDiffOn_iff_contDiffOn.mp bself,ez,fun a h=>?_⟩
  change e (Φ (e.symm a,0))=a
  rw [zero,e.right_inv ((ez a).1 h)]

#print axioms the_real_corotating_motion_in_one_fixed_original_angular_chart_has_a_smooth_open_native_recut_and_its_zero_time_is_identity
#print axioms the_same_fixed_alpha_scaled_height_and_native_first_jet_give_the_true_uniform_zero_time_spatial_column_limit_on_the_original_compact_annulus

end
end EMClassification.Tod3.C30RSeatFlux
