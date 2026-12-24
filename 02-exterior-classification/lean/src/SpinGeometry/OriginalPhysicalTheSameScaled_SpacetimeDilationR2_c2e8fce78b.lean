
import C30RSeatSpin.OriginalPhysicalTheSameNormalizedDegenerateOrbitProductGivesTheTrueScaledCartesianCylinderOnEveryActualAngularRoomR3
import C30RSeatEndsTheMatchedGlobalStationaryProductCarriesEachOriginalPhysicalModelZeroEventAlongItsEntireTrueTimeOrbitWithTheIdenticalParameterAndTheIdenticalMaterialLabel
import C30RSeatEndsTheActualNormalizedAnnularMaterialWriterOfTheChargedEndIsExactlyItsOriginalScaledGaussianWriterInEveryGenuineReceivingChartAfterOneBoundedCorotatingPhaseR2

/-! The scaled three-dimensional annular coordinates are the spatial
coordinates of the actual four-dimensional near-horizon writer. A graph
height changes the material time AND the original moving angle. Both come
from the same global matched clock and the physical stationary action. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Tod4 RestHarmonic C30RSeatEnds ClassificationInput
open Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => (ℝ × ℝ)
local notation "PC" => 𝓘(ℝ,E)
variable {M S C : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace C] [ChartedSpace E C]

private theorem the_true_four_dimensional_phase_vector_reads_its_prescribed_three_parts (a : ℝ×(ℝ×E)) :
    originalLinearPhaseReading (originalChargedNativePhaseVector a)=a := by
  apply Prod.ext
  · simp [originalLinearPhaseReading,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
  · apply Prod.ext
    · simp [originalLinearPhaseReading,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
    · ext <;> simp [originalLinearPhaseReading,originalChargedNativePhaseVector,chargedGaussianAngleInjection,
        chargedGaussianAngleProjection,axisRead,eAxis]

theorem the_actual_final_graph_uses_the_same_degenerate_end_time_and_moving_angle_in_its_original_rescaled_spacetime_event
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    (N : RestActualOriginalPhysicalEndReceipt H τ) (time : M→ℝ)
    (clock : ∀p:H.actualOutsideOpen,N.product.symm p=(time p.val,H.actualOrbitProjection p))
    (k : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×C))
    (b δ : ℝ) (bd : Real.exp (-b)≤δ) (kt : k.target=Ioi b×ˢ(univ:Set C))
    (up : Bool) (P : ℝ→C→C) (J : ℝ→ℝ×C→M) (Γ : C→ℝ) (Φ : C×ℝ→C)
    (invariant : ∀t y,Γ (Φ (y,t))=Γ y)
    (zero : ∀d>b,∀θ : C,
      let p := J (Γ θ*Real.exp (-d)) (-Real.exp d,Φ (θ,d))
      ∃hp:p∈H.outside,k.symm (d,θ)=H.actualOrbitProjection ⟨p,hp⟩ ∧ time p=0)
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen) (σq : ∀q,H.actualOrbitProjection (σ q)=q) :
    let Q := OrbitSpace H.flow H.outside
    let G := fun (r t : ℝ) (y : C)=>let a:=Φ (y,-Real.log r); J (Γ a*r) (t-1/r,a)
    (∀r∈Ioo (0:ℝ) δ,∀t v θ,G r (t+orientedStationaryTime up v) (P (orientedStationaryTime up v) θ)=
      H.flow.eval v (G r t θ)) →
    ∀(i : C)(s : ℝ)(e : OpenPartialHomeomorph Q SpaceModel),e.source⊆k.source →
      e.target=originalCylinderAxisCL ⁻¹' (Ioo 0 (Real.exp (s-b))×ˢ(chartAt E i).target) →
      (∀y∈e.target,k (e.symm y)=(s-Real.log (y 0),(chartAt E i).symm (originalCylinderAxisCL y).2) ∧
        (k (e.symm y)).1= -Real.log (Real.exp (-s)*y 0)) →
      ∀y∈e.target,
        let q:=e.symm y
        let ε:=Real.exp (-s)
        let r:=ε*y 0
        let θ:=(chartAt E i).symm (originalCylinderAxisCL y).2
        let v:=time (σ q).val
        let u:=orientedStationaryTime up v
        let η:=P u θ
        ((σ q).val=G r u η) ∧
        ∀j : C,η∈(chartAt E j).source →
          (σ q).val=originalChargedScaledCorotatingEvent J j Γ Φ ε
            (originalChargedNativePhaseVector (ε*u,y 0,(chartAt E j) η)) := by
  intro Q G eqv i s e es et er y hy q ε r θ v u η
  have qk : q∈k.source := es (e.map_target hy)
  let d := (k q).1
  have K : k q=(d,θ) := by
    apply Prod.ext
    · rfl
    · change (k (e.symm y)).2=(chartAt E i).symm (originalCylinderAxisCL y).2
      exact congrArg (fun a:ℝ×C=>a.2) (er y hy).1
  have D : b<d := by
    have D₀ := k.map_source qk
    rw [K,kt] at D₀
    exact D₀.1
  have zq : k.symm (d,θ)=q := by rw [←K,k.left_inv qk]
  have yp : 0<y 0 := by
    have h := hy
    rw [et] at h
    exact h.1.1
  have ep : 0<ε := Real.exp_pos _
  have rp : 0<r := mul_pos ep yp
  have dr : d= -Real.log r := (er y hy).2
  have rd : Real.exp (-d)=r := by rw [dr,neg_neg,Real.exp_log rp]
  have inr : r∈Ioo (0:ℝ) δ :=
    ⟨rp,rd ▸ (Real.exp_lt_exp.mpr (neg_lt_neg D)).trans_le bd⟩
  let Z := fun (d : ℝ) (z : C)=>J (Γ z*Real.exp (-d)) (-Real.exp d,Φ (z,d))
  have shift := (the_true_zero_cut_of_each_final_physical_end_model_reads_the_identical_event_on_its_original_stationary_orbit_for_every_real_global_time
      N time clock b (fun d z=>k.symm (d,z)) Z zero d D θ v).1
  have zG : Z d θ=G r 0 θ := by
    have a : -Real.log (Real.exp (-d))=d := by rw [Real.log_exp,neg_neg]
    have w : 1/Real.exp (-d)=Real.exp d := by rw [one_div,Real.exp_neg,inv_inv]
    rw [←rd]
    change J (Γ θ*Real.exp (-d)) (-Real.exp d,Φ (θ,d))=
      J (Γ (Φ (θ,-Real.log (Real.exp (-d))))*Real.exp (-d))
        (0-1/Real.exp (-d),Φ (θ,-Real.log (Real.exp (-d))))
    rw [a,w,invariant,zero_sub]
  have asGraph : N.product (v,q)=σ q := by
    have B : N.product.symm (σ q)=(v,q) := by rw [clock,σq]
    exact (congrArg N.product B.symm).trans (N.product.apply_symm_apply _)
  have same : (σ q).val=G r u η := by
    rw [zq,asGraph,zG] at shift
    have motion := eqv r inr 0 v θ
    rw [zero_add] at motion
    exact shift.trans motion.symm
  refine ⟨same,?_⟩
  intro j hj
  let a : ℝ×(ℝ×E) := (ε*u,y 0,(chartAt E j) η)
  change (σ q).val=originalChargedScaledCorotatingEvent J j Γ Φ ε (originalChargedNativePhaseVector a)
  rw [same]
  unfold originalChargedScaledCorotatingEvent
  rw [the_true_four_dimensional_phase_vector_reads_its_prescribed_three_parts]
  let c:=chartAt E j
  change G r u η=J (Γ (Φ (c.symm (c η),-Real.log r))*r)
    ((ε*u)/ε-1/r,Φ (c.symm (c η),-Real.log r))
  rw [c.left_inv hj]
  have ut : (ε*u)/ε=u := by field_simp [ep.ne']
  rw [ut]
end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.the_actual_final_graph_uses_the_same_degenerate_end_time_and_moving_angle_in_its_original_rescaled_spacetime_event
