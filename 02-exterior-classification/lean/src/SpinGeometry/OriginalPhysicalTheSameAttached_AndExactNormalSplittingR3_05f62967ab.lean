import C30RSeatSpin.OriginalPhysicalAllActualFiniteRoomsMakeOneOriginalAttachedSignedCrossingAtlasR2

/-! The normal part of the actual Levi-Civita connection vanishes at each
fixed finite face. The argument uses the measured crossing metric itself,
not an extension of its independent centre value. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinEnd SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000

theorem c30rTod2_true_spatial_face_reflection_pays_first_jet_parity
    (g : SpatialCov2) (x : SpaceModel) (fix : actualGraphFaceReflect x=x)
    (gs : ∀ i j,DifferentiableAt ℝ (fun y=>g y i j) x)
    (r : ∀ i j,(fun y=>g y i j)=ᶠ[𝓝 x]
      (fun y=>actualGraphFaceSign i*actualGraphFaceSign j*g (actualGraphFaceReflect y) i j)) :
    ∀ i j k,normCutSpatialPartial (fun y=>g y i j) x k=
      actualGraphFaceSign i*actualGraphFaceSign j*actualGraphFaceSign k*normCutSpatialPartial (fun y=>g y i j) x k := by
  intro i j k
  let F := actualGraphFaceReflect.toLinearIsometry.toContinuousLinearMap
  have Fx : F x=x := fix
  have d : DifferentiableAt ℝ (fun y=>g y i j) (F x) := Fx.symm ▸ gs i j
  have P := (d.hasFDerivAt.comp x F.hasFDerivAt).const_mul (actualGraphFaceSign i*actualGraphFaceSign j)
  let reflectEntry : SpaceModel→ℝ := fun y=>actualGraphFaceSign i*actualGraphFaceSign j*g (F y) i j
  have eq : fderiv ℝ (fun y=>g y i j) x=fderiv ℝ reflectEntry x := (r i j).fderiv_eq
  have hd : fderiv ℝ reflectEntry x =
      (actualGraphFaceSign i*actualGraphFaceSign j) • (fderiv ℝ (fun y=>g y i j) (F x)).comp F := by
    simpa only [reflectEntry,Function.comp_apply] using P.fderiv
  change (fderiv ℝ (fun y=>g y i j) x) (endUnitAxis k)=_
  calc
    _ = (fderiv ℝ reflectEntry x) (endUnitAxis k) := congrArg (fun A:SpaceModel→L[ℝ]ℝ=>A (endUnitAxis k)) eq
    _ = _ := by
      unfold normCutSpatialPartial
      rw [hd,_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
        show F (endUnitAxis k)=actualGraphFaceSign k • endUnitAxis k from actualGraphFaceReflect_axis k,
        map_smul,smul_eq_mul,Fx] <;> ring

theorem c30rTod2_true_spatial_face_reflection_pays_zero_normal_connections_in_slots
    (g : SpatialCov2) (x : SpaceModel) (fix : actualGraphFaceReflect x=x)
    (gs : ∀ i j,DifferentiableAt ℝ (fun y=>g y i j) x)
    (r : ∀ i j,(fun y=>g y i j)=ᶠ[𝓝 x]
      (fun y=>actualGraphFaceSign i*actualGraphFaceSign j*g (actualGraphFaceReflect y) i j))
    (hp : IsUnit (g x).det) (h00 : g x 0 0≠0) :
    (∀ i : Fin 2,g x 0 i.succ=0 ∧ g x i.succ 0=0 ∧ (g x)⁻¹ 0 i.succ=0) ∧
    ∀ i j : Fin 2,
      (1/2:ℝ)*∑ k : Ix3,(g x)⁻¹ 0 k*(
        normCutSpatialPartial (fun y=>g y j.succ k) x i.succ+
        normCutSpatialPartial (fun y=>g y i.succ k) x j.succ-
        normCutSpatialPartial (fun y=>g y i.succ j.succ) x k)=0 := by
  have sg₀ : actualGraphFaceSign 0= -1 := by simp [actualGraphFaceSign]
  have sga (i : Fin 2) : actualGraphFaceSign i.succ=1 := by simp [actualGraphFaceSign]
  have p (i : Fin 2) : g x 0 i.succ=0 ∧ g x i.succ 0=0 := by
    have F := (r 0 i.succ).self_of_nhds
    have J := (r i.succ 0).self_of_nhds
    simp only [fix,sg₀,sga] at F J
    exact ⟨by linarith only [F],by linarith only [J]⟩
  have inv (i : Fin 2) : (g x)⁻¹ 0 i.succ=0 := by
    have E := congrArg (fun h : SpinRealMatrix=>h 0 i.succ) (Matrix.mul_nonsing_inv (g x) hp)
    change ((g x)*(g x)⁻¹) 0 i.succ=(1:SpinRealMatrix) 0 i.succ at E
    rw [Matrix.mul_apply,Fin.sum_univ_succ] at E
    have Z : (∑ j : Fin 2,g x 0 j.succ*((g x)⁻¹ j.succ i.succ))=0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [(p j).1,zero_mul]
    rw [Z,add_zero,Matrix.one_apply,if_neg (Ne.symm (Fin.succ_ne_zero i))] at E
    exact (mul_eq_zero.mp E).resolve_left h00
  have d := c30rTod2_true_spatial_face_reflection_pays_first_jet_parity g x fix gs r
  refine ⟨fun i=>⟨(p i).1,(p i).2,inv i⟩,fun i j=>?_⟩
  have P := d j.succ 0 i.succ
  have Q := d i.succ 0 j.succ
  have R := d i.succ j.succ 0
  simp only [sg₀,sga] at P Q R
  have p₀ : normCutSpatialPartial (fun y=>g y j.succ 0) x i.succ=0 := by linarith only [P]
  have q₀ : normCutSpatialPartial (fun y=>g y i.succ 0) x j.succ=0 := by linarith only [Q]
  have r₀ : normCutSpatialPartial (fun y=>g y i.succ j.succ) x 0=0 := by linarith only [R]
  rw [Finset.sum_eq_zero]
  · exact mul_zero _
  · intro k _
    refine Fin.cases ?_ (fun a=>?_) k
    · rw [p₀,q₀,r₀,add_zero,sub_zero,mul_zero]
    · rw [inv a,zero_mul]



private theorem direct_spatial_reflection_pull (g : SpatialCov2) (z : SpaceModel) (i j : Ix3) :
    actualNativeSpatialMetricPull g actualGraphFaceReflect z i j =
      actualGraphFaceSign i*actualGraphFaceSign j*g (actualGraphFaceReflect z) i j := by
  let R := actualGraphFaceReflect.toLinearIsometry.toContinuousLinearMap
  have d : fderiv ℝ actualGraphFaceReflect z=R := R.hasFDerivAt.fderiv
  have J : actualSpatialTransferMatrix R=Matrix.diagonal actualGraphFaceSign := by
    ext a b
    rw [actual_spatial_transfer_axis,show R (endUnitAxis b)=actualGraphFaceSign b • endUnitAxis b
      from actualGraphFaceReflect_axis b]
    by_cases t : a=b
    · subst a
      simp [Matrix.diagonal_apply,endUnitAxis]
    · simp [Matrix.diagonal_apply,endUnitAxis,t,Ne.symm t]
  unfold actualNativeSpatialMetricPull
  rw [d,J,Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

def C30RTod2ActualFixedFaceHasItsOwnGeodesicAndNormalGram (g : SpatialCov2) (z : SpaceModel) : Prop :=
  0<g z 0 0 ∧
    (∀ a:Fin 2,g z 0 a.succ=0 ∧ g z a.succ 0=0 ∧ (g z)⁻¹ 0 a.succ=0) ∧
    ∀ a b:Fin 2,actualNativeSpinGamma g a.succ z 0 b.succ=0

theorem c30rTod2_the_same_actual_crossing_and_its_true_reflected_copy_force_its_own_normal_angular_gram_and_levi_civita_slots
    {X : Type*} [TopologicalSpace X] (K : ActualSpinMetricDoubleRoom X) (ρ : X ≃ₜ X)
    (coord : ∀x∈K.chart.source,K.chart (ρ x)=actualGraphFaceReflect (K.chart x))
    (compat : ∀x∈K.chart.source,K.compatibleAt (K.copy ρ) x)
    (sy : ∀z∈K.chart.target,∀i j,K.gram z i j=K.gram z j i)
    (pd : ∀z∈K.chart.target,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (K.gram z) v)
    (x : X) (hx : x∈K.chart.source) (zero : K.chart x 0=0) :
    C30RTod2ActualFixedFaceHasItsOwnGeodesicAndNormalGram K.gram (K.chart x) := by
  let z := K.chart x
  have zT : z∈K.chart.target := K.chart.map_source hx
  have zfix : actualGraphFaceReflect z=z := by
    apply PiLp.ext
    intro i
    rw [actualGraphFaceReflect_slot]
    by_cases e : i=0
    · subst i
      change actualGraphFaceSign 0*K.chart x 0=K.chart x 0
      rw [zero,mul_zero]
    · simp [actualGraphFaceSign,e]
  let F : SpaceModel→SpaceModel := (K.copy ρ).chart ∘ K.chart.symm
  have gEq (y : SpaceModel) (hy : y∈K.chart.target) : F=ᶠ[𝓝 y] actualGraphFaceReflect :=
    (K.chart.open_target.eventually_mem hy).mono (fun t ht=>by
      change K.chart (ρ (K.chart.symm t))=actualGraphFaceReflect t
      exact (coord (K.chart.symm t) (K.chart.map_target ht)).trans
        (congrArg actualGraphFaceReflect (K.chart.right_inv ht)))
  have eq (y : SpaceModel) (hy : y∈K.chart.target) : K.gram y=
      actualNativeSpatialMetricPull K.gram actualGraphFaceReflect y := by
    have P := (compat (K.chart.symm y) (K.chart.map_target hy)).2
    change K.gram (K.chart (K.chart.symm y))=
      actualNativeSpatialMetricPull K.gram F (K.chart (K.chart.symm y)) at P
    rw [K.chart.right_inv hy] at P
    rw [P]
    unfold actualNativeSpatialMetricPull
    rw [(gEq y hy).fderiv_eq,(gEq y hy).eq_of_nhds]
  have gParity (i j : Ix3) : (fun y=>K.gram y i j)=ᶠ[𝓝 z]
      (fun y=>actualGraphFaceSign i*actualGraphFaceSign j*K.gram (actualGraphFaceReflect y) i j) :=
    (K.chart.open_target.eventually_mem zT).mono (fun t ht=>
      (congrArg (fun m:SpinRealMatrix=>m i j) (eq t ht)).trans (direct_spatial_reflection_pull K.gram t i j))
  have reg (i j:Ix3) : DifferentiableAt ℝ (fun y=>K.gram y i j) z :=
    ((K.smooth i j).contDiffAt (K.chart.open_target.mem_nhds zT)).differentiableAt (by simp)
  have d : IsUnit (K.gram z).det := isUnit_iff_ne_zero.mpr (K.positive z zT).ne'
  have p00 : 0<K.gram z 0 0 := (actual_spin_cholesky_coefficients (K.gram z) (sy z zT) (pd z zT)).1
  obtain ⟨blocks,Γ⟩ :=
    c30rTod2_true_spatial_face_reflection_pays_zero_normal_connections_in_slots K.gram z zfix reg gParity d p00.ne'
  refine ⟨p00,blocks,fun a b=>?_⟩
  rw [actualNativeSpinGamma,norm_original_true_spatial_Christoffel_axes]
  have e := Γ a b
  rw [Finset.mul_sum] at e
  simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,one_mul] using e

theorem c30rTod2_the_zero_section_of_each_actual_attached_room_is_its_own_old_angular_sphere
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (U : Set X)
    (r : X→ℝ) (J : U≃ₜY×Ioo (-(1/2:ℝ)) (1/2))
    (read : ∀u:U,(J u).2.val=r u.val) (angle : Y≃ₜActualEndUnitSphere) :
    Nonempty ({x:X | x∈U ∧ r x=0}≃ₜActualEndUnitSphere) := by
  let z : Ioo (-(1/2:ℝ)) (1/2) := ⟨0,by norm_num,by norm_num⟩
  let toFace (y:Y) : {x:X | x∈U ∧ r x=0} :=
    ⟨(J.symm (y,z)).val,(J.symm (y,z)).property,by
      rw [←read (J.symm (y,z)),J.apply_symm_apply]⟩
  let toAngle (x : {x:X | x∈U ∧ r x=0}) : Y := (J ⟨x.val,x.property.1⟩).1
  have hc₁ : Continuous toFace :=
    (continuous_subtype_val.comp (J.symm.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _
  have hc₂ : Continuous toAngle :=
    continuous_fst.comp (J.continuous.comp (continuous_subtype_val.subtype_mk _))
  let E : Y≃ₜ{x:X|x∈U ∧ r x=0} :=
    { toFun := toFace
      invFun := toAngle
      left_inv := by
        intro y
        change (J (J.symm (y,z))).1=y
        rw [J.apply_symm_apply]
      right_inv := by
        intro q
        let u : U := ⟨q.val,q.property.1⟩
        have he : (toAngle q,z)=J u :=
          Prod.ext rfl (Subtype.ext ((read u).trans q.property.2).symm)
        apply Subtype.ext
        change (J.symm (toAngle q,z)).val=q.val
        rw [he,J.symm_apply_apply]
      continuous_toFun := hc₁
      continuous_invFun := hc₂ }
  exact ⟨E.symm.trans angle⟩

#print axioms c30rTod2_the_same_actual_crossing_and_its_true_reflected_copy_force_its_own_normal_angular_gram_and_levi_civita_slots
#print axioms c30rTod2_the_zero_section_of_each_actual_attached_room_is_its_own_old_angular_sphere
end
end EMClassification.Tod3.C30RSeatFlux
