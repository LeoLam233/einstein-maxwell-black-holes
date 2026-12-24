import TOD4_SCHAUDER_ACTUAL_COMMON_RELATIVE_SCALED_SOURCE
import TOD4_SCHAUDER_ACTUAL_INTERPOLATION_ABSORPTION_CONSTANT_R2
import TOD4_SCHAUDER_ACTUAL_WEIGHTED_HESSIAN_ABSORB_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_ROWS_R4

/-! Keep the real r² source factor through the interpolation.
In particular the genuine first derivative term from
div(A∇u) is absorbed even as the radius goes to zero. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphDriftCorrectedLoad (f : SpaceModel→ℝ) (b : Ix3→SpaceModel→ℝ)
    (u : SpaceModel→ℝ) : SpaceModel→ℝ :=
  fun x=>f x-∑ j : Ix3,b j x*graphDir (endUnitAxis j) u x

theorem actualGraph_actual_drift_source_Holder
    (O : Set SpaceModel) (α S B V : ℝ) (B₀ : 0≤B) (V₀ : 0≤V)
    (f : SpaceModel→ℝ) (b : Ix3→SpaceModel→ℝ) (u : SpaceModel→ℝ)
    (F : ActualGraphLocalScalarHolderBound O α S f)
    (hb : ∀ j,ActualGraphLocalScalarHolderBound O α B (b j))
    (hv : ∀ j,ActualGraphLocalScalarHolderBound O α V (graphDir (endUnitAxis j) u)) :
    ActualGraphLocalScalarHolderBound O α (S+6*B*V) (actualGraphDriftCorrectedLoad f b u) := by
  have D := actualGraph_Holder_local_scalar_sum O α (Finset.univ : Finset Ix3)
    (fun _=>2*B*V) (fun j x=>b j x*graphDir (endUnitAxis j) u x)
    (fun j _=>actualGraph_local_scalar_Holder_product O α B V B₀ V₀ _ _ (hb j) (hv j))
  have H : ActualGraphLocalScalarHolderBound O α (6*B*V)
      (fun x=>∑ j : Ix3,b j x*graphDir (endUnitAxis j) u x) := by
    convert D using 1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  refine ⟨fun x hx=>(abs_sub _ _).trans (add_le_add (F.1 x hx) (H.1 x hx)),?_⟩
  intro x hx y hy
  let Q := fun z=>∑ j : Ix3,b j z*graphDir (endUnitAxis j) u z
  change |(f x-Q x)-(f y-Q y)|≤(S+6*B*V)*‖x-y‖^α
  rw [show (f x-Q x)-(f y-Q y)=(f x-f y)-(Q x-Q y) by ring,add_mul]
  exact (abs_sub _ _).trans (add_le_add (F.2 x hx y hy) (H.2 x hx y hy))

theorem actualGraph_true_scaled_drift_interpolation_cost
    (α τ d ε U K : ℝ) (α₁ : α<1)
    (τ₀ : 0<τ) (d₀ : 0<d) (d₁ : d≤1) (U₀ : 0≤U) (K₀ : 0≤K) :
    let t := τ*d
    let r := ε*d
    r^2*(4*(U/(t*t^α))+6*(K*t^(1-α)))≤
      ε^2*(4*U/(τ*τ^α))+6*(r^2*K)*τ^(1-α) := by
  intro t r
  have τa : 0<τ^α := Real.rpow_pos_of_pos τ₀ _
  have da : 0<d^α := Real.rpow_pos_of_pos d₀ _
  have dt : d/(d^α)=d^(1-α) := by
    calc
      _ = d^(1:ℝ)/d^α := by rw [Real.rpow_one]
      _ = d^(1-α) := (Real.rpow_sub d₀ 1 α).symm
  have dp : d^(1-α)≤1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow d₀.le d₁ (sub_nonneg.mpr α₁.le)
  have a :
      r^2*(4*(U/(t*t^α))) = (ε^2*(4*U/(τ*τ^α)))*(d^(1-α)) := by
    dsimp only [r,t]
    rw [Real.mul_rpow τ₀.le d₀.le,←dt]
    field_simp [τ₀.ne',τa.ne',d₀.ne',da.ne']
  have b : t^(1-α)≤τ^(1-α) := Real.rpow_le_rpow
    (mul_nonneg τ₀.le d₀.le) (mul_le_of_le_one_right τ₀.le d₁) (sub_nonneg.mpr α₁.le)
  have hA : 0≤ε^2*(4*U/(τ*τ^α)) := by positivity
  have hK : 0≤6*(r^2*K) := by positivity
  rw [mul_add,a]
  exact add_le_add (mul_le_of_le_one_right hA dp) (by
    rw [show r^2*(6*(K*t^(1-α)))=6*(r^2*K)*t^(1-α) by ring]
    exact mul_le_mul_of_nonneg_left b hK)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_actual_drift_source_Holder
#print axioms EMClassification.Tod4.actualGraph_true_scaled_drift_interpolation_cost
