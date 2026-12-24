import integration_tod3.SpinActualOneWholeOriginalSphericalCrossingIsOnePuncturedCartesianChartWithUnitSeam
import integration_tod3.SpinActualTheConstructedDoubleContainsTheSameOriginalOpenSectionAndItsRealCollarsReachEverySeamPoint
import integration_tod3.RecoveryActualOuterChordEstimate

/-! Starting with one genuine original spherical collar, use its own
angle and signed boundary height. This produces the single annular
chart required at the actual spin seam, its complete positive band,
its nonzero domain, and the exact Cartesian inversion under the
original reflection. No annular return or per-angle chart is assumed. -/
namespace EMClassification.Tod3.SpinEnd
open Set Function Filter Metric Topology Tod4 SpinClifford
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9300000

variable {X : Type*} [TopologicalSpace X]

theorem actual_spin_one_true_original_spherical_collar_produces_its_own_reflection_inversion_and_the_entire_positive_band_without_a_second_collar
    (b : X → ℝ) (V : Set X) (Vo : IsOpen V) (L : ℝ) (Lp : 0<L)
    (C : V ≃ₜ ActualEndUnitSphere × Ico (0:ℝ) L)
    (read : ∀ x : V,(C x).2.val=b x.val)
    (w : actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct b V) :
    let P := actualSpinGenuineOriginalOpenHalfOfConstructedDouble b
    let U := actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct b V
    let ρ := actualSpinTrueCompactHeightDoubleReflection b
    ∃ e : OpenPartialHomeomorph (ActualSpinCompactHeightDouble b) SpaceModel,
      e.source=U ∧ e.target=({0}ᶜ:Set SpaceModel) ∧
      (∀ x∈e.source,ρ x∈e.source) ∧ (∀ x∈e.source,e x ≠ 0) ∧
      (∀ x∈e.source,e (ρ x)=((‖e x‖^2)⁻¹:ℝ) • e x) ∧
      Nonempty ((Subtype.val : P → ActualSpinCompactHeightDouble b) ⁻¹' e.source : Set P) ∧
      Nonempty (((Subtype.val : P → ActualSpinCompactHeightDouble b) ⁻¹' e.source : Set P) ≃ₜ
        ActualEndUnitSphere × Ioo (0:ℝ) L) := by
  classical
  intro P U ρ
  let J := actualSpinTrueSignedCompactDoubleCrossingProduct b V L C read
  obtain ⟨e,src,tgt,written⟩ :=
    actual_spin_the_whole_genuine_bifurcating_spherical_collar_is_one_open_crossing_chart_of_the_constructed_double b V Vo L Lp C read w
  have toU {x : ActualSpinCompactHeightDouble b} (h : x∈e.source) : x∈U := by
    change x∈actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct b V
    rwa [src] at h
  have fromU {x : ActualSpinCompactHeightDouble b} (h : x∈U) : x∈e.source := by
    rw [src]
    exact h
  have rKeep (x : ActualSpinCompactHeightDouble b) (hx : x∈e.source) : ρ x∈e.source := by
    rw [src] at hx ⊢
    exact hx
  have nonzero (x : ActualSpinCompactHeightDouble b) (hx : x∈e.source) : e x≠0 := by
    have h := e.map_source hx
    rw [tgt] at h
    exact h
  have ret (x : ActualSpinCompactHeightDouble b) (hx : x∈e.source) :
      e (ρ x)=((‖e x‖^2)⁻¹:ℝ) • e x := by
    let y : U := ⟨x,toU hx⟩
    let z : U := ⟨ρ x,toU (rKeep x hx)⟩
    let a := (J y).1
    let t := (J y).2
    let r := (actualSpinTrueSignedCollarRadialHomeomorph L Lp t).val
    have angular : (J z).1=a := rfl
    have signed : (J z).2.val= -t.val := rfl
    have r₁ : (actualSpinTrueSignedCollarRadialHomeomorph L Lp (J z).2).val = r⁻¹ := by
      let t' : Ioo (-L) L := ⟨-t.val,neg_lt_neg t.property.2,by linarith only [t.property.1]⟩
      have ts : (J z).2=t' := Subtype.ext signed
      rw [ts]
      exact (actual_spin_the_original_signed_collar_radius_is_one_on_the_face_and_reciprocal_on_its_copy L Lp t).2
    have rp : 0<r := (actualSpinTrueSignedCollarRadialHomeomorph L Lp t).property
    have u : ‖a.val‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using a.property
    have e₀ : e x=r • a.val := written y
    have e₁ : e (ρ x)=r⁻¹ • a.val := by
      rw [←r₁,←angular]
      exact written z
    have n : ‖e x‖=r := by rw [e₀,norm_smul,Real.norm_of_nonneg rp.le,u,mul_one]
    have scale : (r^2)⁻¹*r=r⁻¹ := by field_simp [rp.ne'] <;> ring
    rw [e₁,n,e₀,smul_smul,scale]
  let T := ((Subtype.val : P → ActualSpinCompactHeightDouble b) ⁻¹' e.source : Set P)
  let toProd : T → ActualEndUnitSphere × Ioo (0:ℝ) L := fun x =>
    let y : U := ⟨x.val.val,toU x.property⟩
    ((J y).1,⟨(J y).2.val,x.val.property,(J y).2.property.2⟩)
  let pair : ActualEndUnitSphere × Ioo (0:ℝ) L → ActualEndUnitSphere × Ioo (-L) L := fun a =>
    (a.1,⟨a.2.val,(neg_lt_zero.mpr Lp).trans a.2.property.1,a.2.property.2⟩)
  let fromProd : ActualEndUnitSphere × Ioo (0:ℝ) L → T := fun a =>
    let y := J.symm (pair a)
    ⟨⟨y.val,by
        change 0<actualSpinSignedCompactHeightDouble b y.val
        have eq : (J y).2.val=(pair a).2.val := congrArg (fun v : ActualEndUnitSphere × Ioo (-L) L => v.2.val) (J.apply_symm_apply (pair a))
        change 0<(J y).2.val
        rw [eq]
        exact a.2.property.1⟩,
      fromU y.property⟩
  have toPair (x : T) : pair (toProd x)=J ⟨x.val.val,toU x.property⟩ :=
    Prod.ext rfl (Subtype.ext rfl)
  have left : LeftInverse fromProd toProd := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    change (J.symm (pair (toProd x))).val=x.val.val
    rw [toPair,J.symm_apply_apply]
  have right : RightInverse fromProd toProd := by
    intro a
    have eq : pair (toProd (fromProd a))=pair a := by
      rw [toPair]
      have v : (⟨(fromProd a).val.val,toU (fromProd a).property⟩ : U) = J.symm (pair a) := Subtype.ext rfl
      rw [v,J.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · exact congrArg (fun v : ActualEndUnitSphere × Ioo (-L) L=>v.1) eq
    · apply Subtype.ext
      exact congrArg (fun v : ActualEndUnitSphere × Ioo (-L) L=>v.2.val) eq
  have jx : Continuous (fun x : T => (⟨x.val.val,toU x.property⟩ : U)) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have toC : Continuous toProd :=
    (continuous_fst.comp (J.continuous.comp jx)).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp (J.continuous.comp jx))).subtype_mk _)
  have pairC : Continuous pair := continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have fromC : Continuous fromProd := ((continuous_subtype_val.comp (J.symm.continuous.comp pairC)).subtype_mk _).subtype_mk _
  have S : Nonempty ActualEndUnitSphere := by
    refine ⟨⟨endUnitAxis 0,?_⟩⟩
    simpa only [Metric.mem_sphere,dist_zero_right] using EMClassification.Tod3.Recovery.actual_recovery_end_axis_norm 0
  let a : ActualEndUnitSphere × Ioo (0:ℝ) L :=
    ⟨Classical.choice S,⟨L/2,half_pos Lp,half_lt_self Lp⟩⟩
  exact ⟨e,src,tgt,rKeep,nonzero,ret,⟨fromProd a⟩,
    ⟨{toFun := toProd,invFun := fromProd,left_inv := left,right_inv := right,continuous_toFun := toC,continuous_invFun := fromC}⟩⟩

#print axioms actual_spin_one_true_original_spherical_collar_produces_its_own_reflection_inversion_and_the_entire_positive_band_without_a_second_collar
end
end EMClassification.Tod3.SpinEnd
