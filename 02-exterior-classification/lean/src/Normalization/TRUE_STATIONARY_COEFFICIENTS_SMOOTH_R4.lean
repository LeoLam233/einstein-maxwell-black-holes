import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2
import TOD2_NORM_ACTUAL_EXPLICIT_SPATIAL_SHIFT_DUAL_R2
import TOD2_NORM_ACTUAL_GRAM_ROOT_PAIR_NATIVE_JET_R2
import TOD2_NORM_ACTUAL_PLANAR_TWIST_COEFFICIENT_R2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TOD2_NORM_ACTUAL_CONTDIFF_FINITE_SUM

/-! Every order-zero coefficient in the adapted frame is a smooth
function of the actual symmetric stationary-metric slots wherever its
literal denominators are nonzero. No independent slow field or frame
derivative is supplied. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 3950000

def normActualStationaryGramCoordinates
    (h:Matrix (Fin 3) (Fin 3) ℝ) (b:Fin 3→ℝ) : NormGramCoordinates :=
  let K := normTransverseActualSpatialGram h b
  (K 0 0,K 0 1,K 1 1)

def normActualFixedSpatialShiftSquare
    (h:Matrix (Fin 3) (Fin 3) ℝ) (b:Fin 3→ℝ) : ℝ :=
  b ⬝ᵥ normActualFixedSpatialShiftDual h b

def normActualFixedSpatialUnitShift
    (h:Matrix (Fin 3) (Fin 3) ℝ) (b:Fin 3→ℝ) : Fin 3→ℝ :=
  fun i=>(normActualFixedSpatialShiftLength h b)⁻¹*normActualFixedSpatialShiftDual h b i

theorem norm_true_stationary_shift_lapse_smooth
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S:Set E) (f:E→ℝ) (h:E→Matrix (Fin 3) (Fin 3) ℝ) (b:E→Fin 3→ℝ)
    (hf:ContDiffOn ℝ ∞ f S)
    (hh:∀i j,ContDiffOn ℝ ∞ (fun x=>h x i j) S)
    (hb:∀i,ContDiffOn ℝ ∞ (fun x=>b x i) S)
    (hd:∀x∈S,(h x).det≠0)
    (B:∀x∈S,0<normActualFixedSpatialShiftSquare (h x) (b x))
    (L:∀x∈S,0<f x+(normActualFixedSpatialShiftLength (h x) (b x))^2) :
    (∀i,ContDiffOn ℝ ∞ (fun x=>normActualFixedSpatialShiftDual (h x) (b x) i) S) ∧
    ContDiffOn ℝ ∞ (fun x=>normActualFixedSpatialShiftLength (h x) (b x)) S ∧
    ContDiffOn ℝ ∞ (fun x=>normActualFixedSpatialLapse (f x) (h x) (b x)) S ∧
    ∀i,ContDiffOn ℝ ∞ (fun x=>normActualFixedSpatialUnitShift (h x) (b x) i) S := by
  have hi (i j:Fin 3) := actualMatrix_inverse_coefficient_contDiffOn S h hh hd i j
  have dual (i:Fin 3) :
      ContDiffOn ℝ ∞ (fun x=>normActualFixedSpatialShiftDual (h x) (b x) i) S := by
    unfold normActualFixedSpatialShiftDual Matrix.mulVec dotProduct
    exact norm_actual_contDiffOn_finite_sum S Finset.univ _ (fun j _=>(hi i j).mul (hb j))
  have bs : ContDiffOn ℝ ∞ (fun x=>normActualFixedSpatialShiftSquare (h x) (b x)) S := by
    unfold normActualFixedSpatialShiftSquare dotProduct
    exact norm_actual_contDiffOn_finite_sum S Finset.univ _ (fun j _=>(hb j).mul (dual j))
  have br : ContDiffOn ℝ ∞ (fun x=>normActualFixedSpatialShiftLength (h x) (b x)) S :=
    bs.sqrt (fun x hx=>(B x hx).ne')
  have nr : ContDiffOn ℝ ∞ (fun x=>normActualFixedSpatialLapse (f x) (h x) (b x)) S :=
    (hf.add (br.pow 2)).sqrt (fun x hx=>(L x hx).ne')
  have nz (x:E) (hx:x∈S) : normActualFixedSpatialShiftLength (h x) (b x)≠0 :=
    (Real.sqrt_pos.mpr (B x hx)).ne'
  exact ⟨dual,br,nr,fun j=>(br.inv nz).mul (dual j)⟩

theorem norm_true_stationary_spatial_gram_coordinates_smooth
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S:Set E) (h:E→Matrix (Fin 3) (Fin 3) ℝ) (b:E→Fin 3→ℝ)
    (hh:∀i j,ContDiffOn ℝ ∞ (fun x=>h x i j) S)
    (hb:∀i,ContDiffOn ℝ ∞ (fun x=>b x i) S)
    (B:∀x∈S,b x (2:Fin 3)≠0) :
    ContDiffOn ℝ ∞ (fun x=>normActualStationaryGramCoordinates (h x) (b x)) S := by
  have u (i:Fin 2) (a:Fin 3) :
      ContDiffOn ℝ ∞ (fun x=>normTransverseActualHorizontal (b x) i a) S := by
    unfold normTransverseActualHorizontal
    exact contDiffOn_const.sub ((((hb i.castSucc).div (hb 2) B)).mul contDiffOn_const)
  have g (i j:Fin 2) : ContDiffOn ℝ ∞ (fun x=>normTransverseActualSpatialGram (h x) (b x) i j) S := by
    unfold normTransverseActualSpatialGram Matrix.mulVec dotProduct
    exact norm_actual_contDiffOn_finite_sum S Finset.univ _ (fun a _=>(u i a).mul
      (norm_actual_contDiffOn_finite_sum S Finset.univ _ (fun z _=>(hh a z).mul (u j z))))
  exact (g 0 0).prodMk ((g 0 1).prodMk (g 1 1))

theorem norm_true_stationary_Gram_pair_smooth_on_open
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S:Set E) (O:IsOpen S) (r:E→NormGramCoordinates)
    (hr:ContDiffOn ℝ ∞ r S)
    (H:∀x∈S,0<(r x).1 ∧ 0<(r x).2.2 ∧ 0<(r x).1*(r x).2.2-(r x).2.1^2)
    (i j:Fin 2) :
    ContDiffOn ℝ ∞ (fun x=>normGramPositiveRootAt (r x) i j) S ∧
    ContDiffOn ℝ ∞ (fun x=>normGramPositiveInverseRootAt (r x) i j) S := by
  refine ⟨?_,?_⟩ <;> intro x hx
  · obtain ⟨a,c,d⟩ := H x hx
    exact ((norm_gram_root_pair_CTop (r x) a c d i j).1.comp x
      ((hr x hx).contDiffAt (O.mem_nhds hx))).contDiffWithinAt
  · obtain ⟨a,c,d⟩ := H x hx
    exact ((norm_gram_root_pair_CTop (r x) a c d i j).2.comp x
      ((hr x hx).contDiffAt (O.mem_nhds hx))).contDiffWithinAt

end
end EMClassification
#print axioms EMClassification.norm_true_stationary_shift_lapse_smooth
#print axioms EMClassification.norm_true_stationary_spatial_gram_coordinates_smooth
#print axioms EMClassification.norm_true_stationary_Gram_pair_smooth_on_open
