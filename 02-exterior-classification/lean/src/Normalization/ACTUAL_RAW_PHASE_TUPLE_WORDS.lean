import TOD2_NORM_ACTUAL_SIMPLE_PHASE_FAMILY_GEOMETRY_R2
import TOD2_NORM_WEIGHTED_FINITE_AFFINE_JETS_R2
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Convert each exact original Cartesian f,b,h slot to the
same finite parameter phase in the sup norm, without losing
an ordinary derivative or choosing a new radius. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4640
set_option maxHeartbeats 3050000
local notation "E" => SpaceModel

def normStationaryRawNullBase : NormStationaryRawPhase :=
  (0,fun i=>if i=2 then 1 else 0,fun i j=>if i=j then 1 else 0)

def normActualStationaryRawPhaseField
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) : E→NormStationaryRawPhase :=
  fun x=>(f x,b x,fun i j=>h x i j)

theorem norm_actual_phase_field_from_original_words
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (x:E)
    (W₀ W₁ W₂:ℝ) (w0:0≤W₀) (w1:0≤W₁)
    (F:NormWeightedCartesianJet f 0 x W₀ W₁ W₂)
    (B:∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i) (if i=2 then 1 else 0) x W₀ W₁ W₂)
    (H:∀i j:Ix3,NormWeightedCartesianJet (fun y=>h y i j) (if i=j then 1 else 0) x W₀ W₁ W₂) :
    let p := normActualStationaryRawPhaseField f b h
    DifferentiableAt ℝ p x ∧
    ‖p x-normStationaryRawNullBase‖≤W₀ ∧
    ∀k:Ix3,‖fderiv ℝ p x (endUnitAxis k)‖≤W₁ := by
  intro p
  let VF := fun x:E=>f x
  let VB := fun x:E=>b x
  let VH := fun x:E=>fun i j:Ix3=>h x i j
  have rf : DifferentiableAt ℝ VF x := F.reg.differentiableAt (by decide)
  have rb : DifferentiableAt ℝ VB x := differentiableAt_pi.2 (fun i=>(B i).reg.differentiableAt (by decide))
  have rh : DifferentiableAt ℝ VH x := differentiableAt_pi.2 (fun i=>
    differentiableAt_pi.2 (fun j=>(H i j).reg.differentiableAt (by decide)))
  have rp : DifferentiableAt ℝ p x := rf.prodMk (rb.prodMk rh)
  refine ⟨rp,?_,?_⟩
  · unfold p normActualStationaryRawPhaseField normStationaryRawNullBase
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff]
    exact ⟨F.value,(pi_norm_le_iff_of_nonneg w0).mpr (fun i=>(B i).value),
      (pi_norm_le_iff_of_nonneg w0).mpr (fun i=>(pi_norm_le_iff_of_nonneg w0).mpr (fun j=>(H i j).value))⟩
  · intro k
    let u := endUnitAxis k
    have comp := (rf.hasFDerivAt.prodMk (rb.hasFDerivAt.prodMk rh.hasFDerivAt)).fderiv
    have D : fderiv ℝ p x u=(fderiv ℝ VF x u,(fderiv ℝ VB x u,fderiv ℝ VH x u)) :=
      congrArg (fun P:E→L[ℝ]NormStationaryRawPhase=>P u) comp
    have db (i:Ix3) : (fderiv ℝ VB x u) i=fderiv ℝ (fun y=>b y i) x u := by
      let L : (Ix3→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj i
      exact (congrArg (fun T:E→L[ℝ]ℝ=>T u) (L.hasFDerivAt.comp x rb.hasFDerivAt).fderiv).symm
    have dh (i j:Ix3) : (fderiv ℝ VH x u) i j=fderiv ℝ (fun y=>h y i j) x u := by
      let L₁ : (Ix3→Ix3→ℝ)→L[ℝ](Ix3→ℝ) := ContinuousLinearMap.proj i
      let L₂ : (Ix3→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj j
      exact (congrArg (fun T:E→L[ℝ]ℝ=>T u) ((L₂.comp L₁).hasFDerivAt.comp x rh.hasFDerivAt).fderiv).symm
    change ‖fderiv ℝ p x u‖≤W₁
    rw [D]
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    refine ⟨F.first k,(pi_norm_le_iff_of_nonneg w1).mpr (fun i=>?_),
      (pi_norm_le_iff_of_nonneg w1).mpr (fun i=>(pi_norm_le_iff_of_nonneg w1).mpr (fun j=>?_))⟩
    · rw [db i,Real.norm_eq_abs]
      exact (B i).first k
    · rw [dh i j,Real.norm_eq_abs]
      exact (H i j).first k

end
end EMClassification
#print axioms EMClassification.norm_actual_phase_field_from_original_words
