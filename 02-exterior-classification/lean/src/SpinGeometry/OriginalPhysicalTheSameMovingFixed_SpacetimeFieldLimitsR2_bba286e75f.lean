import C30RSeatSpin.OriginalPhysicalTheSameFixedAlphaFinalGraphFirstJetsConvergeToTheirOwnZeroTimePhysicalColumnsR3
import C30RSeatSpin.OriginalPhysicalTheSameScaledPrimitiveLimitsGiveTheActualUniformPositiveFinalHorizontalCylinderGramR3
import C30RSeatSpin.OriginalPhysicalTheActualNormalizedStaticTimeModelSuppliesItsOwnThreePositiveSpatialColumnsForTheFinalCylinderR3

/-! The original ambient estimates are given on a real corotating
annulus, not along a separately chosen terminal graph. The graph's
actual phase approaches its own zero-time phase; the matching compact
buffer keeps the moves in the original ambient room. This transports
each old field limit to the identical physical final graph event. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic C30RSeatEnds StationaryRicci ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)

theorem the_same_old_uniform_ambient_field_limit_is_read_on_the_actual_moving_graph_when_the_late_physical_events_stay_in_its_buffer
    {X I P Z : Type*} [TopologicalSpace X] [UniformSpace P] [UniformSpace Z]
    (K : Set X) (Kc : IsCompact K) (l : Filter I)
    (p : I→X→P) (p₀ : X→P) (pc : ContinuousOn p₀ K) (hu : TendstoUniformlyOn p p₀ l K)
    (B V : Set P) (Vo : IsOpen V) (sub : V⊆B) (mem0 : MapsTo p₀ K V)
    (F : I→P→Z) (F₀ : P→Z) (F0 : ContinuousOn F₀ V) (rate : TendstoUniformlyOn F F₀ l B) :
    (∀ᶠ n in l,MapsTo (p n) K V) ∧
      TendstoUniformlyOn (fun n=>F n ∘ p n) (F₀ ∘ p₀) l K := by
  have pOkay : p₀ '' K⊆V := MapsTo.image_subset mem0
  obtain ⟨U,Uu,_,small⟩ := lebesgue_number_of_compact_open (Kc.image_of_continuousOn pc) Vo pOkay
  have keep : ∀ᶠ n in l,MapsTo (p n) K V := by
    filter_upwards [hu U Uu] with n hn
    exact fun x hx=>small (p₀ x) ⟨x,hx,rfl⟩ (hn x hx)
  have c := the_same_compact_limit_transports_uniformly_through_its_open_continuous_physical_read
    K Kc l p p₀ pc hu V Vo mem0 F₀ F0
  refine ⟨keep,?_⟩
  intro U Uu
  obtain ⟨S,Su,inside⟩ := comp_mem_uniformity_sets Uu
  filter_upwards [c S Su,rate S Su,keep] with n cur fam hK
  intro x hx
  exact inside ⟨F₀ (p n x),cur x hx,fam (p n x) (sub (hK hx))⟩

theorem the_same_scaled_final_graph_uniformly_approaches_its_own_fixed_alpha_zero_time_phase_in_the_true_native_room
    {I : Type*} (l : Filter I) (K : Set W) (Kc : IsCompact K)
    (A : (ℝ×Y)→Y) (O : Set (ℝ×Y)) (Oo : IsOpen O) (Ac : ContinuousOn A O)
    (zero : ∀a : Y,(0,a)∈O→A (0,a)=a)
    (inside : ∀x∈K,(0,actualEndFixedAlphaDirection x)∈O)
    (v : I→W→ℝ) (v0 : TendstoUniformlyOn v (fun _=>0) l K) :
    let z := fun n (x : W)=>originalChargedFixedAlphaPhaseLinear (v n x,actualEndFixedAlphaRadius x,
      A (-(actualEndFixedAlphaRadius x*v n x),actualEndFixedAlphaDirection x))
    let z₀ := fun x : W=>originalChargedFixedAlphaPhaseLinear (0,originalCylinderAxisCL x)
    ContinuousOn z₀ K ∧ TendstoUniformlyOn z z₀ l K := by
  intro z z₀
  let r := actualEndFixedAlphaRadius
  let a := actualEndFixedAlphaDirection
  let move : W×ℝ→ℝ×Y := fun p=>(-(r p.1*p.2),a p.1)
  let V := move ⁻¹' O
  let read : W×ℝ→E := fun p=>originalChargedFixedAlphaPhaseLinear (p.2,r p.1,A (move p))
  let p := fun n x=>(x,v n x)
  let p₀ := fun x : W=>(x,(0:ℝ))
  have mc : Continuous move :=
    (((r.continuous.comp continuous_fst).mul continuous_snd).neg).prodMk (a.continuous.comp continuous_fst)
  have rCont : ContinuousOn read V :=
    originalChargedFixedAlphaPhaseLinear.continuous.comp_continuousOn
      (continuous_snd.continuousOn.prodMk
        ((r.continuous.comp continuous_fst).continuousOn.prodMk
          (Ac.comp mc.continuousOn (fun _ h=>h))))
  have p₀c : ContinuousOn p₀ K := (continuous_id.prodMk continuous_const).continuousOn
  have xin : MapsTo p₀ K V := by
    intro x hx
    change (-(r x*0),a x)∈O
    simpa only [mul_zero,neg_zero] using inside x hx
  have di : TendstoUniformlyOn (fun _ : I=>(id : W→W)) id l K :=
    fun _ h=>Filter.Eventually.of_forall (fun _ _ _=>refl_mem_uniformity h)
  have together : TendstoUniformlyOn p p₀ l K :=
    fun U hU=>tendsto_diag.eventually ((di.prodMk v0) U hU)
  have out := the_same_compact_limit_transports_uniformly_through_its_open_continuous_physical_read
    K Kc l p p₀ p₀c together V (Oo.preimage mc) xin read rCont
  refine ⟨?_,?_⟩
  · have t : Continuous (fun x : W=>((0:ℝ),originalCylinderAxisCL x)) := continuous_const.prodMk originalCylinderAxisCL.continuous
    exact (originalChargedFixedAlphaPhaseLinear.continuous.comp t).continuousOn
  · intro U hU
    filter_upwards [out U hU] with n hn
    intro x hx
    have ev := hn x hx
    have e : read (p₀ x)=z₀ x := by
      change originalChargedFixedAlphaPhaseLinear (0,r x,A (-(r x*0),a x))=_
      rw [mul_zero,neg_zero,zero (a x) (inside x hx)]
      rfl
    rw [e] at ev
    exact ev

private theorem the_fixed_alpha_phase_then_its_exact_original_reader (p : ℝ×(ℝ×Y)) :
    originalLinearPhaseReading (originalChargedFixedAlphaPhaseLinear p)=p := by
  change originalLinearPhaseReading (originalChargedNativePhaseVector p)=p
  apply Prod.ext
  · simp [originalLinearPhaseReading,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
  · apply Prod.ext
    · simp [originalLinearPhaseReading,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
    · ext <;> simp [originalLinearPhaseReading,originalChargedNativePhaseVector,chargedGaussianAngleInjection,
        chargedGaussianAngleProjection,axisRead,eAxis]

private theorem the_original_reader_then_its_exact_fixed_alpha_phase (p : E) :
    originalChargedFixedAlphaPhaseLinear (originalLinearPhaseReading p)=p := by
  change originalChargedNativePhaseVector (originalLinearPhaseReading p)=p
  ext i
  fin_cases i <;> simp [originalLinearPhaseReading,originalChargedNativePhaseVector,chargedGaussianAngleInjection,
    chargedGaussianAngleProjection,axisRead,eAxis]

def actualOriginalFixedAlphaPhaseEquiv : (ℝ×(ℝ×Y)) ≃L[ℝ] E :=
  let e : (ℝ×(ℝ×Y)) ≃ₗ[ℝ] E :=
    {toFun := originalChargedFixedAlphaPhaseLinear
     invFun := originalLinearPhaseReading
     left_inv := the_fixed_alpha_phase_then_its_exact_original_reader
     right_inv := the_original_reader_then_its_exact_fixed_alpha_phase
     map_add' := originalChargedFixedAlphaPhaseLinear.map_add
     map_smul' := originalChargedFixedAlphaPhaseLinear.map_smul}
  e.toContinuousLinearEquiv

theorem the_true_original_static_model_axis_receipt_pays_the_exact_same_model_bundle_for_the_fixed_alpha_cylinder_Gram
    (G : Cov2) (z : E) (γ : Y→L[ℝ]Y→L[ℝ]ℝ) (Γ r : ℝ) (Γ₀ : 0<Γ) (r₀ : 0<r)
    (drift y₀ : Y) (U : ℂ) (U₀ : U≠0)
    (sym : ∀u v : Y,γ u v=γ v u) (pos : ∀u : Y,u≠0→0<γ u u)
    (row : ∀i j : Ix4,G z i j=actualNHDegenerateStaticTimeModel γ Γ r drift
      (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j))) :
    let p : NativeOriginalEndGramParameters :=
      (G z,originalChargedFixedAlphaPhaseLinear (0,0,y₀),
        fun i=>originalChargedFixedAlphaPhaseLinear (0,originalCylinderAxisCL (endUnitAxis i)),U)
    (∃ (L : W→L[ℝ]E) (Y₀ : W),p.2.1=L Y₀ ∧
      (∀i : Ix3,p.2.2.1 i=L (endUnitAxis i)) ∧ p.2.2.2≠0 ∧
      (∀u w : W,sameEndCylinderUseOriginalMatrix p (L u) (L w)=sameEndCylinderUseOriginalMatrix p (L w) (L u)) ∧
      ∀u : W,u≠0→0<sameEndCylinderUseOriginalMatrix p (L u) (L u)) ∧
    0<(nativeOriginalEndSameScaledGram p).det := by
  intro p
  let e := actualOriginalFixedAlphaPhaseEquiv
  let L := e.toContinuousLinearMap.comp ((0:W→L[ℝ]ℝ).prod originalCylinderAxisCL.toContinuousLinearMap)
  let Y₀ := originalCylinderAxisCL.symm (0,y₀)
  let T := originalChargedFixedAlphaPhaseLinear (0,0,y₀)
  let old := chartB G z
  have Tread : e.symm T=(0,0,y₀) := the_fixed_alpha_phase_then_its_exact_original_reader (0,0,y₀)
  have Lread (i : Ix3) : p.2.2.1 i=L (endUnitAxis i) := rfl
  have row' (i j : Ix4) : G z i j=actualNHDegenerateStaticTimeModel γ Γ r drift
      (e.symm (eAxis i)) (e.symm (eAxis j)) := row i j
  have h := the_actual_original_corotating_static_time_model_in_its_same_native_columns_supplies_the_positive_zero_time_plane_and_all_rank_transformed_Gram_prices
    G z γ Γ r Γ₀ r₀ drift y₀ e.symm T Tread sym pos row' (Complex.normSq U) (Complex.normSq_pos.mpr U₀)
  have g (u v : E) : sameEndCylinderUseOriginalMatrix p u v=old u v := by
    change chartB (fun _=>G z) 0 u v=chartB G z u v
    rw [chartB_eval,chartB_eval]
  use ⟨L,Y₀,h.1,Lread,U₀,fun u v=>by rw [g,g];exact h.2.2.1 u v,fun u u0=>by rw [g];exact h.2.2.2.1 u u0⟩
  have hE : nativeOriginalEndSameScaledGram p=(fun i j=>
      nativeOriginalEndCylinderRankForm old T (Complex.normSq U) (L (endUnitAxis i)) (L (endUnitAxis j))) := by
    ext i j
    change nativeOriginalEndCylinderRankForm (sameEndCylinderUseOriginalMatrix p) T (Complex.normSq U)
      (p.2.2.1 i) (p.2.2.1 j)=_
    rw [the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression,
      the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression]
    simp only [g,Lread]
  rw [hE]
  exact h.2.2.2.2.2

#print axioms the_true_original_static_model_axis_receipt_pays_the_exact_same_model_bundle_for_the_fixed_alpha_cylinder_Gram
#print axioms the_same_old_uniform_ambient_field_limit_is_read_on_the_actual_moving_graph_when_the_late_physical_events_stay_in_its_buffer
#print axioms the_same_scaled_final_graph_uniformly_approaches_its_own_fixed_alpha_zero_time_phase_in_the_true_native_room

end
end EMClassification.Tod3.C30RSeatFlux
