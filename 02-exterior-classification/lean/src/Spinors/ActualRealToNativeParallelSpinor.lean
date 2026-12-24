import integration_tod3.SpinActualNativeCoreScaledSystem
import integration_tod3.SpinActualMarkedHilbertFrames
import integration_tod3.SpinActualClassicalToPhysicalWeakLimit
import integration_tod3.SpinActualCompactPlusConnectionCoefficients

/-! Reconstruct one honest complex spinor from the four real
components of the same parallel limit. Its coordinate covariant
equations are precisely the native physical plus-connection. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinWeak SpinCompactness TopologicalSpace
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

def actualSpinOfRealSlots (q : SpinRealSlot→ℝ) : Spin :=
  fun j=>(q (j,false):ℂ)+(q (j,true):ℂ)*Complex.I

theorem actualSpinOfRealSlots_reads (q : SpinRealSlot→ℝ) (j : SpinRealSlot) :
    readSpinRealSlot (actualSpinOfRealSlots q) j=q j := by
  rcases j with ⟨i,b⟩
  cases b <;> simp [actualSpinOfRealSlots,readSpinRealSlot]

theorem readSpinRealSlot_injective {z w : Spin} (H : ∀ a,readSpinRealSlot z a=readSpinRealSlot w a) :
    z=w := by
  funext i
  apply Complex.ext
  · exact H (i,false)
  · exact H (i,true)

theorem actual_native_plus_equation_from_same_four_real_parallel_rows
    (O : Opens CubePoint) (h : SpatialCov2) (E : SpaceModel→Tangent)
    (v : SpinRealSlot→CubePoint→ℝ) (V : ∀ a,ContDiffOn ℝ ∞ (v a) O)
    (rows : ∀ i a y,y∈O→
      chartDirectional (cubeCoordinate i) (v a) y=
        ∑ b,actualNativePlusRealRow h E i a b (actualSpaceCubeCL.symm y)*v b y) :
    let Ω := actualSpaceCubeCL ⁻¹' (O : Set CubePoint)
    let q := fun y=>actualSpinOfRealSlots (fun a=>v a (actualSpaceCubeCL y))
    (∀ j,ContDiffOn ℝ ∞ (fun y=>q y j) Ω) ∧
    ∀ y∈Ω,∀ i,actualNativeSpinPartial i q y=actualNativePlusCoordinateLower h y (E y) i (q y) := by
  intro Ω q
  have Ωo : IsOpen Ω := O.isOpen.preimage actualSpaceCubeCL.continuous
  have S (a : SpinRealSlot) : ContDiffOn ℝ ∞ (v a ∘ actualSpaceCubeCL) Ω :=
    (V a).comp actualSpaceCubeCL.contDiff.contDiffOn (fun _ hx=>hx)
  have Q (j : Fin 2) : ContDiffOn ℝ ∞ (fun y=>q y j) Ω := by
    change ContDiffOn ℝ ∞ (fun y=>(v (j,false) (actualSpaceCubeCL y):ℂ)+
      (v (j,true) (actualSpaceCubeCL y):ℂ)*Complex.I) Ω
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (S (j,false))).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (S (j,true))).mul contDiffOn_const)
  refine ⟨Q,?_⟩
  intro y hy i
  apply readSpinRealSlot_injective
  intro a
  rw [←actual_native_real_spin_slot_commutes_with_same_axis_derivative q y i a
      (fun j=>(((Q j) y hy).contDiffAt (Ωo.mem_nhds hy)).differentiableAt (by simp)),
    actual_native_real_spin_endomorphism_matrix]
  have u : (fun y=>readSpinRealSlot (q y) a)=(v a ∘ actualSpaceCubeCL) :=
    funext (fun x=>actualSpinOfRealSlots_reads _ a)
  rw [u]
  have D := actual_native_spin_scalar_partial_transport (v a ∘ actualSpaceCubeCL) y i
    (((S a y hy).contDiffAt (Ωo.mem_nhds hy)).differentiableAt (by simp))
  have e : (fun t=>(v a ∘ actualSpaceCubeCL) (actualSpaceCubeCL.symm t))=v a :=
    funext (fun t=>congrArg (v a) (actualSpaceCubeCL.apply_symm_apply t))
  rw [e] at D
  rw [←D,rows i a (actualSpaceCubeCL y) hy,actualSpaceCubeCL.symm_apply_apply]
  exact Finset.sum_congr rfl (fun b _=>congrArg
    (fun r : ℝ=>actualNativePlusRealRow h E i a b y*r) (actualSpinOfRealSlots_reads (fun a=>v a (actualSpaceCubeCL y)) b).symm)

#print axioms actualSpinOfRealSlots_reads
#print axioms actual_native_plus_equation_from_same_four_real_parallel_rows
end
end EMClassification.Tod3.SpinClifford
