import C30RSeatSpin.OriginalPhysicalTheSameModTwoAngularFillingsRemoveTheTrueCollarSpinSignMonodromyR2
import C30RTod5TheActualDeepStationaryProductOrientsTheVerySameNativeConvexAngularRoomsR5

namespace EMClassification.Tod4
open Set Filter Function Matrix Topology
open Tod3.Recovery Tod3.SpinObstruction Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 2))
local notation "I" => 𝓘(ℝ,ℝ×ℝ)

private theorem c30rTod5_real_orientation_bit_flip_twice : (1:ZMod 2)+1=0 := by decide

private theorem c30rTod5_orientation_bit_subtract_one : (0:ZMod 2)-1=1 := by decide

private theorem c30rTod5_actual_two_angle_det_reads_the_native_Jacobian (A:E₂→L[ℝ]E₂) :
    (c30rTod5NativeAngularJacobian A).det=LinearMap.det A.toLinearMap := by
  let B : Module.Basis (Fin 2) ℝ E₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have basis (j:Fin 2) : B j=knActualAngularAxis j := by
    ext l
    simp [B,knActualAngularAxis,EuclideanSpace.single_apply,eq_comm]
  have read : c30rTod5NativeAngularJacobian A=LinearMap.toMatrix B B A.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply,basis]
    simp [c30rTod5NativeAngularJacobian,B]
  rw [read,LinearMap.det_toMatrix]

/-- The real sign of each native angular chart transition is a
locally constant Z/2-valued cocycle. The original angular singular
fillings kill this cocycle on the same carrier. In particular the
orientation needed before constructing a constant-gravity clock
does not require the already time-normalized physical log collar. -/
theorem c30rTod5_the_original_angular_gram_charts_get_compatible_true_handedness_from_the_same_native_mod_two_cycles
    {C:Type*} [TopologicalSpace C] [ChartedSpace (ℝ×ℝ) C] [IsManifold I ∞ C]
    [LocallyPathConnectedSpace C] [PathConnectedSpace C]
    (center:C) (e:C→OpenPartialHomeomorph C E₂)
    (own:∀ i,i∈(e i).source) (conn:∀i,IsPreconnected (e i).target)
    (fw:∀i,ContMDiffOn I I₂ ∞ (e i) (e i).source)
    (bw:∀i,ContMDiffOn I₂ I ∞ (e i).symm (e i).target)
    (filled:∀z:NativeChain C 1,nativeDel1 C z=0→∃v:NativeChain C 2,nativeDel2 C v=z) :
    ∃ ε:C→ℝ,(∀i,ε i=1∨ε i= -1) ∧
      ∀ i j z,z∈(e i).target→(e i).symm z∈(e j).source→
        0<ε i*(c30rTod5NativeAngularJacobian (fderiv ℝ ((e j) ∘ (e i).symm) z)).det*ε j := by
  classical
  let f (i j:C) : E₂→E₂ := (e j) ∘ (e i).symm
  let J (i j:C) (z:E₂) := fderiv ℝ (f i j) z
  let det (i j x:C) := LinearMap.det (J i j (e i x)).toLinearMap
  have sm (i j:C) (z:E₂) (Z:z∈(e i).target) (Y:(e i).symm z∈(e j).source) :
      ContDiffAt ℝ ∞ (f i j) z :=
    (((fw j).contMDiffAt ((e j).open_source.mem_nhds Y)).comp z
     ((bw i).contMDiffAt ((e i).open_target.mem_nhds Z))).contDiffAt
  have self (i x:C) (X:x∈(e i).source) : det i i x=1 := by
    have eq:f i i=ᶠ[𝓝 (e i x)] (id:E₂→E₂) :=
      ((e i).open_target.eventually_mem ((e i).map_source X)).mono (fun y Y=>(e i).right_inv Y)
    change LinearMap.det (fderiv ℝ (f i i) (e i x)).toLinearMap=1
    rw [eq.fderiv_eq,fderiv_id]
    exact LinearMap.det_id
  have cycle (i j k x:C) (XI:x∈(e i).source) (XJ:x∈(e j).source) (XK:x∈(e k).source) :
      det j k x*det i j x=det i k x := by
    let z:=e i x
    have zI:z∈(e i).target := (e i).map_source XI
    have w:(e i).symm z=x:=(e i).left_inv XI
    have jz:f i j z=e j x:=congrArg (e j) w
    have d₁:DifferentiableAt ℝ (f i j) z := (sm i j z zI (w.symm ▸ XJ)).differentiableAt (by simp)
    have d₂:DifferentiableAt ℝ (f j k) (f i j z) := by
      rw [jz]
      exact (sm j k (e j x) ((e j).map_source XJ) (((e j).left_inv XJ).symm ▸ XK)).differentiableAt (by simp)
    have n : ∀ᶠ u in 𝓝 z,(e i).symm u∈(e j).source :=
      (((e i).continuousOn_symm.continuousAt ((e i).open_target.mem_nhds zI)).tendsto).eventually
        ((e j).open_source.mem_nhds (w.symm ▸ XJ))
    have eq : f j k ∘ f i j=ᶠ[𝓝 z] f i k := by
      filter_upwards [n] with u U
      change e k ((e j).symm (e j ((e i).symm u)))=e k ((e i).symm u)
      rw [(e j).left_inv U]
    have d := ((d₂.hasFDerivAt.comp z d₁.hasFDerivAt).congr_of_eventuallyEq eq.symm).fderiv
    rw [jz] at d
    have p : J i k (e i x)=(J j k (e j x)).comp (J i j (e i x)) := d
    dsimp only [det]
    rw [p]
    exact (LinearMap.det_comp _ _).symm
  have nz(i j x:C) (XI:x∈(e i).source) (XJ:x∈(e j).source) : det i j x≠0 := by
    intro z
    have h := cycle i j i x XI XJ XI
    rw [z,mul_zero,self _ _ XI] at h
    exact zero_ne_one h
  have detc (i j x:C) (XI:x∈(e i).source) (XJ:x∈(e j).source) : ContinuousAt (det i j) x := by
    have cx := (e i).continuousOn.continuousAt ((e i).open_source.mem_nhds XI)
    let z:=e i x
    have w:(e i).symm z=x:=(e i).left_inv XI
    have h := sm i j z ((e i).map_source XI) (w.symm ▸ XJ)
    have D : ContinuousAt (J i j) z := (h.fderiv_right (m:=0) (by simp)).continuousAt
    have O : ContinuousAt (fun u:E₂=>c30rTod5NativeAngularJacobian (J i j u)) z := by
      apply continuousAt_pi.mpr
      intro a
      apply continuousAt_pi.mpr
      intro b
      let col : E₂→L[ℝ]ℝ := PiLp.proj 2 (fun _:Fin 2=>ℝ) a
      have colD : ContinuousAt (fun u:E₂=>J i j u (knActualAngularAxis b)) z :=
        D.clm_apply (continuousAt_const : ContinuousAt (fun _ : E₂=>knActualAngularAxis b) z)
      exact col.continuous.continuousAt.comp colD
    have ce (a b:Fin 2) : ContinuousAt (fun u:E₂=>c30rTod5NativeAngularJacobian (J i j u) a b) z :=
      continuousAt_pi.mp (continuousAt_pi.mp O a) b
    have R : ContinuousAt (fun u:E₂=>(c30rTod5NativeAngularJacobian (J i j u)).det) z := by
      have H := ((ce 0 0).mul (ce 1 1)).sub ((ce 0 1).mul (ce 1 0))
      convert H using 1
      funext u
      exact Matrix.det_fin_two _
    have res := R.comp cx
    change ContinuousAt (fun y=>LinearMap.det (J i j (e i y)).toLinearMap) x
    have eD : (fun y=>LinearMap.det (J i j (e i y)).toLinearMap)=
        (fun u:E₂=>(c30rTod5NativeAngularJacobian (J i j u)).det) ∘ (e i).toPartialEquiv.1 := by
      funext y
      exact (c30rTod5_actual_two_angle_det_reads_the_native_Jacobian (J i j (e i y))).symm
    rw [eD]
    exact res
  let sign (i j x:C) : ZMod 2 := if 0<det i j x then 0 else 1
  have sgC (i j x:C) (X:x∈(e i).source∩(e j).source) :
      sign i j=ᶠ[𝓝 x] fun _=>sign i j x := by
    have dc := (detc i j x X.1 X.2).tendsto
    by_cases p:0<det i j x
    · filter_upwards [dc.eventually (Ioi_mem_nhds p)] with y Y
      simp [sign,p,show 0<det i j y from Y]
    · have n : det i j x<0 := lt_of_le_of_ne (le_of_not_gt p) (nz i j x X.1 X.2)
      filter_upwards [dc.eventually (Iio_mem_nhds n)] with y Y
      simp [sign,p,not_lt_of_ge (show det i j y≤0 from (show det i j y<0 from Y).le)]
  have sgMul (i j k x:C) (XI:x∈(e i).source) (XJ:x∈(e j).source) (XK:x∈(e k).source) :
      sign i j x+sign j k x=sign i k x := by
    have eq := cycle i j k x XI XJ XK
    rcases lt_or_gt_of_ne (nz i j x XI XJ) with Ineg|Ipos <;>
      rcases lt_or_gt_of_ne (nz j k x XJ XK) with Jneg|Jpos
    · have pos : 0<det i k x := eq ▸ mul_pos_of_neg_of_neg Jneg Ineg
      simp only [sign,if_neg Ineg.not_gt,if_neg Jneg.not_gt,if_pos pos]
      exact c30rTod5_real_orientation_bit_flip_twice
    · have neg : det i k x<0 := eq ▸ mul_neg_of_pos_of_neg Jpos Ineg
      simp [sign,Ineg.not_gt,Jpos,neg.not_gt]
    · have neg : det i k x<0 := eq ▸ mul_neg_of_neg_of_pos Jneg Ipos
      simp [sign,Ipos,Jneg.not_gt,neg.not_gt]
    · have pos : 0<det i k x := eq ▸ mul_pos Jpos Ipos
      simp [sign,Ipos,Jpos,pos]
  let A : ActualSignCocycleCover C :=
    { U:=fun i=>(e i).source,open_U:=fun i=>(e i).open_source,mem_U:=own
      sign:=sign,localSign:=sgC,self:=fun i x X=>by simp [sign,self i x X],cycle:=sgMul }
  obtain ⟨a,loc,diff⟩:=the_same_original_sign_cover_has_locally_constant_gauges_from_its_own_mod_two_angular_fillings A center filled
  have ain (i x:C) (X:x∈(e i).source) : a i x=a i i := by
    have source : (e i).symm '' (e i).target=(e i).source := by
      ext y
      exact ⟨fun ⟨z,Z,r⟩=>r ▸ (e i).map_target Z,
        fun Y=>⟨e i y,(e i).map_source Y,(e i).left_inv Y⟩⟩
    have pre : IsPreconnected (e i).source := source ▸ (conn i).image _ (e i).continuousOn_symm
    letI : PreconnectedSpace ↥(e i).source := isPreconnected_iff_preconnectedSpace.mp pre
    have l : IsLocallyConstant (fun y:↥(e i).source=>a i y.val) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro y
      exact (loc i y.val y.property).comp_tendsto continuous_subtype_val.continuousAt
    exact l.apply_eq_of_preconnectedSpace ⟨x,X⟩ ⟨i,own i⟩
  let ε (i:C) : ℝ := if a i i=0 then 1 else -1
  refine ⟨ε,fun i=>by by_cases Z:a i i=0 <;> simp [ε,Z],?_⟩
  intro i j z Z Y
  let x:=(e i).symm z
  have XI:x∈(e i).source := (e i).map_target Z
  have diag : det i j x=(c30rTod5NativeAngularJacobian (J i j z)).det := by
    change LinearMap.det (J i j (e i x)).toLinearMap=_
    rw [(e i).right_inv Z,c30rTod5_actual_two_angle_det_reads_the_native_Jacobian]
  have h := diff i j x ⟨XI,Y⟩
  change a j x-a i x=sign i j x at h
  rw [ain i x XI,ain j x Y] at h
  have bit (u:ZMod 2):u=0∨u=1 := by
    fin_cases u
    · left;rfl
    · right;rfl
  rw [←show J i j z=fderiv ℝ ((e j) ∘ (e i).symm) z from rfl,←diag]
  rcases bit (a i i) with hi|hi <;> rcases bit (a j j) with hj|hj <;>
    by_cases dp:0<det i j x
  all_goals first
    | simpa [ε,hi,hj] using dp
    | have dn : det i j x<0 := lt_of_le_of_ne (le_of_not_gt dp) (nz i j x XI Y)
      simpa [ε,hi,hj] using (neg_pos.mpr dn)
    | simp [hi,hj,sign,dp,c30rTod5_orientation_bit_subtract_one] at h

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_angular_gram_charts_get_compatible_true_handedness_from_the_same_native_mod_two_cycles
