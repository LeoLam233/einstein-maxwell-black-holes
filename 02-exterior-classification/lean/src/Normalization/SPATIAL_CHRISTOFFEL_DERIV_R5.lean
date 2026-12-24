import TOD2_NORM_SPATIAL_CHRISTOFFEL
import TOD2_NORM_AF_INVERSE_DERIV_R2

/-! Ordinary partials of the exact intrinsic Christoffel entries.
The bound retains the derivative of the true inverse and the
actual second derivative of the same supplied spatial metric. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 4900000
local notation "E" => SpaceModel

def normCutGammaNum (h : SpatialCov2) (x : E) (i j l : Ix3) : ℝ :=
  normCutSpatialPartial (fun y=>h y j l) x i+
    normCutSpatialPartial (fun y=>h y i l) x j-normCutSpatialPartial (fun y=>h y i j) x l

def normCutGammaNumDiff (h : SpatialCov2) (x : E) (V : E) (i j l : Ix3) : ℝ :=
  fderiv ℝ (fun y=>normCutSpatialPartial (fun z=>h z j l) y i) x V+
    fderiv ℝ (fun y=>normCutSpatialPartial (fun z=>h z i l) y j) x V-
    fderiv ℝ (fun y=>normCutSpatialPartial (fun z=>h z i j) y l) x V

theorem norm_original_intrinsic_gamma_entry_derivative (h : SpatialCov2) (x V : E) (k i j : Ix3)
    (hC : ∀a b,ContDiffAt ℝ (1+1) (fun y=>h y a b) x)
    (inv : ∀a b,DifferentiableAt ℝ (fun y=>((h y)⁻¹) a b) x) :
    fderiv ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j) k) x V =
      ∑l,(fderiv ℝ (fun y=>((h y)⁻¹) k l) x V*normCutGammaNum h x i j l+
        ((h x)⁻¹) k l*normCutGammaNumDiff h x V i j l)/2 := by
  let n (a b c : Ix3) := fun y=>normCutSpatialPartial (fun z=>h z a b) y c
  have Q (a b c : Ix3) : DifferentiableAt ℝ (n a b c) x :=
    (((hC a b).fderiv_right (m:=1) (by simp)).clm_apply contDiffAt_const).differentiableAt (by decide)
  have D (l : Ix3) : DifferentiableAt ℝ (fun y=>normCutGammaNum h y i j l) x :=
    ((Q j l i).add (Q i l j)).sub (Q i j l)
  have Z (l : Ix3) : DifferentiableAt ℝ (fun y=>((h y)⁻¹) k l*normCutGammaNum h y i j l/2) x := by
    rw [show (fun y=>((h y)⁻¹) k l*normCutGammaNum h y i j l/2)=
      fun y=>((h y)⁻¹) k l*normCutGammaNum h y i j l*(2:ℝ)⁻¹ from funext (fun y=>div_eq_mul_inv _ _)]
    exact ((inv k l).mul (D l)).mul_const (2:ℝ)⁻¹
  have W (l : Ix3) :
      HasDerivAt ((fun y=>((h y)⁻¹) k l*normCutGammaNum h y i j l/2)∘normCutLine x V)
        ((fderiv ℝ (fun y=>((h y)⁻¹) k l) x V*normCutGammaNum h x i j l+
          ((h x)⁻¹) k l*normCutGammaNumDiff h x V i j l)/2) 0 := by
    have a := norm_cut_line_derivative (fun y=>((h y)⁻¹) k l) (A:=V) (inv k l)
    have b := ((norm_cut_line_derivative (n j l i) (A:=V) (Q j l i)).add
      (norm_cut_line_derivative (n i l j) (A:=V) (Q i l j))).sub
      (norm_cut_line_derivative (n i j l) (A:=V) (Q i j l))
    have p := (a.mul b).div_const (2:ℝ)
    have line0 : normCutLine x V 0=x := by simp [normCutLine]
    simp only [Function.comp_apply,line0] at p
    convert p using 1
    · rfl
    · unfold normCutGammaNum normCutGammaNumDiff
      dsimp [n]
      rw [line0]
  have eqGamma : (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j) k)=
      fun y=>∑ l,((h y)⁻¹) k l*normCutGammaNum h y i j l/2 := by
    funext y
    exact norm_original_true_spatial_Christoffel_axes h y k i j
  rw [eqGamma]
  have Y : DifferentiableAt ℝ (fun y=>∑l,((h y)⁻¹) k l*normCutGammaNum h y i j l/2) x :=
    DifferentiableAt.fun_sum (fun l _=>Z l)
  exact (norm_cut_line_derivative _ (A:=V) Y).unique (HasDerivAt.fun_sum (fun l _=>W l))

theorem norm_original_intrinsic_gamma_derivative_price (h : SpatialCov2) (x V : E) (k i j : Ix3)
    (hC : ∀a b,ContDiffAt ℝ (1+1) (fun y=>h y a b) x)
    (inv : ∀a b,DifferentiableAt ℝ (fun y=>((h y)⁻¹) a b) x)
    (H B A C : ℝ) (hH : 0≤H) (hB : 0≤B)
    (V₀ : ∀a b,|((h x)⁻¹) a b|≤H)
    (V₁ : ∀a b,|fderiv ℝ (fun y=>((h y)⁻¹) a b) x V|≤B)
    (U₁ : ∀a b c,|normCutSpatialPartial (fun y=>h y a b) x c|≤A)
    (U₂ : ∀a b c,|fderiv ℝ (fun y=>normCutSpatialPartial (fun z=>h z a b) y c) x V|≤C) :
    |fderiv ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j) k) x V|
      ≤(9/2)*(B*A+H*C) := by
  rw [norm_original_intrinsic_gamma_entry_derivative h x V k i j hC inv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤∑_l:Ix3,(B*(3*A)+H*(3*C))/2 := by
      apply Finset.sum_le_sum
      intro l _
      have p : |normCutGammaNum h x i j l|≤3*A := by
        let a := normCutSpatialPartial (fun y=>h y j l) x i
        let b := normCutSpatialPartial (fun y=>h y i l) x j
        let c := normCutSpatialPartial (fun y=>h y i j) x l
        change |a+b-c|≤3*A
        have f := (abs_sub (a+b) c).trans (add_le_add (abs_add_le a b) le_rfl)
        have q₁ : |a|≤A := U₁ j l i
        have q₂ : |b|≤A := U₁ i l j
        have q₃ : |c|≤A := U₁ i j l
        linarith only [f,q₁,q₂,q₃]
      have q : |normCutGammaNumDiff h x V i j l|≤3*C := by
        let a := fderiv ℝ (fun y=>normCutSpatialPartial (fun z=>h z j l) y i) x V
        let b := fderiv ℝ (fun y=>normCutSpatialPartial (fun z=>h z i l) y j) x V
        let c := fderiv ℝ (fun y=>normCutSpatialPartial (fun z=>h z i j) y l) x V
        change |a+b-c|≤3*C
        have f := (abs_sub (a+b) c).trans (add_le_add (abs_add_le a b) le_rfl)
        have q₁ : |a|≤C := U₂ j l i
        have q₂ : |b|≤C := U₂ i l j
        have q₃ : |c|≤C := U₂ i j l
        linarith only [f,q₁,q₂,q₃]
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (V₁ k l) p (abs_nonneg _) hB)
        (mul_le_mul (V₀ k l) q (abs_nonneg _) hH)
    _ = _ := by simp;ring

end
end EMClassification
#print axioms EMClassification.norm_original_intrinsic_gamma_entry_derivative
#print axioms EMClassification.norm_original_intrinsic_gamma_derivative_price

