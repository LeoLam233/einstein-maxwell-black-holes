import C30RSeatSpin.OriginalPhysicalFinitelyManyActualClosedAngularGaugesMakeTheSameMeasuredUnitDirectionFamilyCompact
import C30RSeatSpin.OriginalPhysicalTheSameCompactNativeAngularAtlasOwnsItsFiniteSmoothWeightsWithTheirClosedSupportsInTheOldRooms
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! The compact parameter space is the genuine unit tangent family of
the same angular screen. The only local tangent coordinate here is the
derivative of the actual selected old chart, with its true manifold inverse. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology Bundle
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => OriginalNativeAnglePlane
local notation "Jℝ" => 𝓘(ℝ,OriginalNativeAnglePlane)

section
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold Jℝ ∞ X]
local notation "TX" => TangentBundle Jℝ X

abbrev actualNativeAngularTangentTrivialization (p : X) :=
  trivializationAt E (TangentSpace Jℝ) p

def actualNativeAngularTangentInverse (p x : X) (v : E) : TX :=
  ⟨x,(actualNativeAngularTangentTrivialization p).symm x v⟩

def actualNativeAngularMeasuredLength
    (γ : X → (E →L[ℝ] E →L[ℝ] ℝ)) (z : TX) : ℝ :=
  Real.sqrt (γ z.1 z.2 z.2)

theorem actual_native_tangent_columns_in_the_old_angular_room_and_the_inverse_are_the_real_two_chart_derivatives
    (p x : X) (hx : x ∈ (chartAt E p).source) (v : E) (z : TX) (hz : z.1=x) :
    (actualNativeAngularTangentInverse p x v).2 =
      mfderiv Jℝ Jℝ (chartAt E p).symm (chartAt E p x) v ∧
    ((actualNativeAngularTangentTrivialization p) z).2 =
      mfderiv Jℝ Jℝ (chartAt E p) z.1 z.2 := by
  have hc : x ∈ (actualNativeAngularTangentTrivialization p).baseSet := hx
  subst x
  constructor
  · change (actualNativeAngularTangentTrivialization p).symm z.1 v = _
    rw [←(actualNativeAngularTangentTrivialization p).symmL_apply (R:=ℝ) hc v]
    have h := TangentBundle.symmL_trivializationAt (I:=Jℝ) hx
    change (actualNativeAngularTangentTrivialization p).symmL ℝ z.1 =
      mfderivWithin Jℝ Jℝ ((extChartAt Jℝ p).symm : E → X) (range Jℝ) (extChartAt Jℝ p z.1) at h
    rw [h]
    change mfderivWithin Jℝ Jℝ ((chartAt E p).symm : E → X) (range Jℝ) (chartAt E p z.1) v = _
    have full : range Jℝ = (univ : Set E) := by
      ext y
      exact ⟨fun _=>mem_univ _,fun _=>⟨y,rfl⟩⟩
    rw [full,mfderivWithin_univ]
  · rw [←(actualNativeAngularTangentTrivialization p).continuousLinearMapAt_apply_of_mem (R:=ℝ) hc z.2]
    exact DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt (I:=Jℝ) hx) _

def actualNativeAngularTrivializationOver
    (p : X) (C : Set X) (inc : C ⊆ (chartAt E p).source) :
    (↥C × E) ≃ₜ ↥((fun z : TX => z.1) ⁻¹' C) := by
  let e := actualNativeAngularTangentTrivialization p
  have cbase {x : X} (h : x∈C) : x∈e.baseSet := inc h
  let f (q : ↥C × E) : ↥((fun z : TX=>z.1) ⁻¹' C) :=
    ⟨actualNativeAngularTangentInverse p q.1.val q.2,q.1.property⟩
  let g (q : ↥((fun z : TX=>z.1) ⁻¹' C)) : ↥C × E :=
    (⟨q.val.1,q.property⟩,(e q.val).2)
  have ca : Continuous (fun q : ↥C × E => (q.1.val,q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have cf : Continuous f :=
    (e.continuousOn_symm.comp_continuous ca
      (fun q=>show (q.1.val,q.2)∈e.baseSet ×ˢ (univ:Set E) from ⟨cbase q.1.property,mem_univ _⟩)).subtype_mk _
  have econt : Continuous fun q : ↥((fun z : TX=>z.1) ⁻¹' C) => e q.val :=
    e.continuousOn.comp_continuous continuous_subtype_val
      (fun q=>e.mem_source.2 (cbase q.property))
  have cg : Continuous g := (continuous_fst.comp econt |>.subtype_mk
    (fun q=>show (e q.val).1∈C from q.property)).prodMk (continuous_snd.comp econt)
  refine ⟨⟨f,g,?_,?_⟩,cf,cg⟩
  · intro q
    have h := e.apply_mk_symm (cbase q.1.property) q.2
    change (⟨q.1.val,q.1.property⟩,(e ⟨q.1.val,e.symm q.1.val q.2⟩).2) = q
    rw [h]
  · intro q
    apply Subtype.ext
    change Bundle.TotalSpace.mk q.val.1 (e.symm q.val.1 (e q.val).2) = q.val
    rw [e.symm_proj_apply q.val (cbase q.property)]

private theorem actual_native_angular_metric_slots_give_joint_continuity_of_their_own_quadratic_length
    (O : Set E) (K : E → (E →L[ℝ] E →L[ℝ] ℝ))
    (c : ∀a b : E, ContinuousOn (fun y => K y a b) O) :
    ContinuousOn (fun z : E×E => Real.sqrt (K z.1 z.2 z.2)) (O ×ˢ univ) := by
  let a : E := (1,0)
  let b : E := (0,1)
  have decomp (v : E) : v = v.1 • a+v.2 • b := by ext <;> simp [a,b]
  have eq (z : E×E) : K z.1 z.2 z.2 =
      z.2.1 * z.2.1 * K z.1 a a + z.2.1 * z.2.2 * (K z.1 a b + K z.1 b a) +
        z.2.2 * z.2.2 * K z.1 b b := by
    have t := decomp z.2
    conv_lhs => rw [t]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have c₀ : ContinuousOn (fun z : E×E => z.2.1) (O×ˢ univ) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have c₁ : ContinuousOn (fun z : E×E => z.2.2) (O×ˢ univ) :=
    (continuous_snd.comp continuous_snd).continuousOn
  have cc (u v : E) : ContinuousOn (fun z : E×E => K z.1 u v) (O×ˢ univ) :=
    (c u v).comp continuous_fst.continuousOn (fun _ hz=>hz.1)
  have tmp := (((c₀.mul c₀).mul (cc a a)).add
    ((c₀.mul c₁).mul ((cc a b).add (cc b a)))).add ((c₁.mul c₁).mul (cc b b))
  exact Real.continuous_sqrt.comp_continuousOn (tmp.congr (fun z _=>eq z))

theorem the_same_original_smooth_angular_metric_has_compact_genuine_unit_tangent_family_and_exact_native_length
    [CompactSpace X] [T2Space X]
    (γ : X → (E →L[ℝ] E →L[ℝ] ℝ))
    (positive : ∀ x (v : E), v≠0 → 0<γ x v v)
    (K : X → E → (E →L[ℝ] E →L[ℝ] ℝ))
    (continuousSlots : ∀ p u v,ContinuousOn (fun y=>K p y u v) (chartAt E p).target)
    (reading : ∀ p x,x∈(chartAt E p).source→∀ u v : E,
      γ x (mfderiv Jℝ Jℝ (chartAt E p).symm (chartAt E p x) u)
        (mfderiv Jℝ Jℝ (chartAt E p).symm (chartAt E p x) v) = K p (chartAt E p x) u v) :
    IsCompact {z : TX | actualNativeAngularMeasuredLength γ z=1} ∧
    ∀ p x,x∈(chartAt E p).source→∀v : E,
      actualNativeAngularMeasuredLength γ (actualNativeAngularTangentInverse p x v) =
        Real.sqrt (K p (chartAt E p x) v v) := by
  classical
  have len (p x : X) (hx : x∈(chartAt E p).source) (v : E) :
      actualNativeAngularMeasuredLength γ (actualNativeAngularTangentInverse p x v) =
        Real.sqrt (K p (chartAt E p x) v v) := by
    have rr := (actual_native_tangent_columns_in_the_old_angular_room_and_the_inverse_are_the_real_two_chart_derivatives p x hx v
      (actualNativeAngularTangentInverse p x v) rfl).1
    change Real.sqrt (γ x (actualNativeAngularTangentInverse p x v).2 (actualNativeAngularTangentInverse p x v).2) = _
    rw [rr,reading p x hx]
  refine ⟨?_,len⟩
  obtain ⟨J,f,sub,_sum,cover⟩ :=
    the_same_compact_original_smooth_angular_atlas_has_finitely_many_native_rooms_with_their_own_closed_supports_and_exact_smooth_weights (X:=X)
  let C (i : ↥J) := tsupport (f i)
  let g (i : ↥J) := actualNativeAngularTrivializationOver i.val (C i) (sub i)
  refine the_actual_unit_direction_family_is_compact_from_its_own_measured_length_in_a_finite_physical_coordinate_cover
    (fun z : TX=>z.1) C (fun i=>(isClosed_tsupport _).isCompact)
    (fun x=>let ⟨i,hi,_⟩:=cover x; ⟨i,subset_tsupport _ hi.ne'⟩)
    g (actualNativeAngularMeasuredLength γ) ?_ ?_ ?_
  · intro i
    let A := chartAt E i.val
    have cx : Continuous (fun z : ↥(C i)×E => A z.1.val) :=
      A.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
        (fun z=>sub i z.1.property)
    have cont := (actual_native_angular_metric_slots_give_joint_continuity_of_their_own_quadratic_length
      A.target (K i.val) (continuousSlots i.val)).comp_continuous (cx.prodMk continuous_snd)
      (fun z=>show (A z.1.val,z.2)∈A.target×ˢ(univ:Set E) from ⟨A.map_source (sub i z.1.property),mem_univ _⟩)
    exact cont.congr (fun z=>(len i.val z.1.val (sub i z.1.property) z.2).symm)
  · intro i x v h
    let e := actualNativeAngularTangentTrivialization i.val
    have hx : x.val∈e.baseSet := sub i x.property
    have ne : e.symm x.val v≠0 := by
      intro ev
      apply h
      have E' := congrArg (e.continuousLinearMapAt ℝ x.val) ev
      rw [←e.symmL_apply (R:=ℝ) hx v,e.continuousLinearMapAt_symmL hx,map_zero] at E'
      exact E'
    change 0<Real.sqrt (γ x.val (e.symm x.val v) (e.symm x.val v))
    exact Real.sqrt_pos.2 (positive _ _ ne)
  · intro i x v a
    have hx := sub i x.property
    change actualNativeAngularMeasuredLength γ (actualNativeAngularTangentInverse i.val x.val (a•v)) =
      |a| * actualNativeAngularMeasuredLength γ (actualNativeAngularTangentInverse i.val x.val v)
    rw [len i.val x.val hx (a•v),len i.val x.val hx v]
    let B := K i.val (chartAt E i.val x.val)
    have e : B (a•v) (a•v) = a^2 * B v v := by
      simp only [map_smul,smul_apply,smul_eq_mul]
      ring
    change Real.sqrt (B (a•v) (a•v)) = |a| * Real.sqrt (B v v)
    rw [e,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq_eq_abs]

#print axioms actual_native_tangent_columns_in_the_old_angular_room_and_the_inverse_are_the_real_two_chart_derivatives
#print axioms the_same_original_smooth_angular_metric_has_compact_genuine_unit_tangent_family_and_exact_native_length
end
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
