import TOD2_WEDGE_ANCHORED_AUTONOMOUS_FIXED_BOX_R2
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! On the actual open side, the actual value/gradient jet,
parametrized by the fixed Volterra time T, solves the very
same autonomous system as the candidate extension. -/
namespace EMClassification
open Set Filter Function GeodesicPath
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4690
set_option maxHeartbeats 4200000

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "X" => (E×ℝ)
local notation "J" => (ℝ×(X→L[ℝ]ℝ))
local notation "V" => (X×X×J)

def normWedgeActualRescaledPath (T:ℝ) (p q:X) (f:X→ℝ) (t:ℝ) : V :=
  let line := (1-t/T) • p+(t/T) • q
  (T⁻¹ • (q-p),line,normOriginalWedgeFirstJet f line)

theorem norm_actual_wedge_rescaled_path_initial_and_terminal
    (T:ℝ) (T0:T≠0) (p q:X) (f:X→ℝ) :
    normWedgeActualRescaledPath T p q f 0=normWedgeAnchoredPhaseStart T (p,q,normOriginalWedgeFirstJet f p) ∧
      (normWedgeActualRescaledPath T p q f T).2.2=normOriginalWedgeFirstJet f q := by
  simp [normWedgeActualRescaledPath,normWedgeAnchoredPhaseStart,T0]

theorem norm_actual_wedge_rescaled_physical_phase_solves_same_ODE
    (a:E→ℝ) (S:Set E) (cs:Convex ℝ S) (top C:ℝ)
    (lip:∀x∈S,∀y∈S,|a x-a y|≤C*‖x-y‖)
    (p q:X) (hp:p.1∈S) (hq:q∈originalWedgeEpigraph a S top)
    (pTop:p.2<top) (inward:C*‖p.1-q.1‖<p.2-q.2)
    (f:X→ℝ) (F:X×J→X→L[ℝ]X→L[ℝ]ℝ)
    (reg:∀x∈originalWedgeEpigraph a S top,DifferentiableAt ℝ f x ∧
      DifferentiableAt ℝ (fderiv ℝ f) x)
    (hessian:∀x∈originalWedgeEpigraph a S top,
      fderiv ℝ (fderiv ℝ f) x=F (x,normOriginalWedgeFirstJet f x))
    (T:ℝ) (hT:0<T) (t:ℝ) (ht:t∈Icc (0:ℝ) T) :
    HasDerivAt (normWedgeActualRescaledPath T p q f)
      (normWedgeAnchoredAutonomousHessian F (normWedgeActualRescaledPath T p q f t)) t := by
  let line := fun s:ℝ=>(1-s) • p+s • q
  let U := normOriginalWedgeFirstJet f
  let d := T⁻¹ • (q-p)
  have par : t/T∈Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hT.le,(div_le_iff₀ hT).mpr (by simpa using ht.2)⟩
  have obj := norm_actual_wedge_first_jet_solves_hessian_graph_on_segment a S cs top C lip p q hp hq
    pTop inward f (fun x y=>F (x,y)) reg hessian (t/T) par
  have lineD : HasDerivAt line (q-p) (t/T) := by
    let L := ContinuousLinearMap.toSpanSingleton ℝ (q-p)
    have src := (L.hasFDerivAt (x:=t/T)).const_add p
    have eq : line=(fun y=>p+L y) := by
      funext y
      change (1-y) • p+y • q=p+y • (q-p)
      rw [sub_smul,one_smul,smul_sub]
      abel
    rw [eq]
    simpa [L] using src.hasDerivAt
  have τ : HasDerivAt (fun s:ℝ=>s/T) T⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const T⁻¹
  have ld : HasDerivAt (line ∘ (fun s:ℝ=>s/T)) (T⁻¹ • (q-p)) t := by
    simpa [ContinuousLinearMap.comp_apply] using (lineD.hasFDerivAt.comp t τ.hasFDerivAt).hasDerivAt
  have ud : HasDerivAt ((U ∘ line) ∘ (fun s:ℝ=>s/T))
      (T⁻¹ • normOriginalWedgeHessianGraphField (fun x y=>F (x,y)) (q-p) (line (t/T)) (U (line (t/T)))) t := by
    simpa [ContinuousLinearMap.comp_apply,U,line] using (obj.hasFDerivAt.comp t τ.hasFDerivAt).hasDerivAt
  have B := (hasDerivAt_const t d).prodMk (ld.prodMk ud)
  change HasDerivAt (normWedgeActualRescaledPath T p q f)
    ((0:X),T⁻¹ • (q-p),T⁻¹ •
      normOriginalWedgeHessianGraphField (fun x y=>F (x,y)) (q-p) (line (t/T)) (U (line (t/T)))) t at B
  convert B using 1
  unfold normWedgeAnchoredAutonomousHessian normWedgeActualRescaledPath normOriginalWedgeHessianGraphField
  simp only [map_smul,U,line]
  rfl

end
end EMClassification
#print axioms EMClassification.norm_actual_wedge_rescaled_path_initial_and_terminal
#print axioms EMClassification.norm_actual_wedge_rescaled_physical_phase_solves_same_ODE
