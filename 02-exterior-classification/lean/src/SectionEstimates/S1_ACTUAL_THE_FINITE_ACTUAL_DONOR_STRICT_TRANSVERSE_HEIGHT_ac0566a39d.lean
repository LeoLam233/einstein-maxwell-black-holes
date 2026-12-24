import TOD4_TOD5_S1_ACTUAL_THE_FINITE_TRUE_DONOR_OVERLAP_LIST_FIXES_ONE_MARGIN_BEFORE_ANY_FINAL_HEIGHT_APPROXIMANT_R2
import TOD4_TOD5_S1_ACTUAL_THE_RECEIVER_PAYS_ITS_OWN_BLEND_ROOM_WITH_THE_REAL_UNSPENT_HALF_CLOCK_TUBE_R3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

def ActualS1NativeBlendPrice.withDonorMargin (R : ActualS1NativeBlendPrice)
    (m : ℝ) (M : 0<m) : ActualS1NativeBlendPrice where
  tube := R.tube
  margin := m
  orientation := R.orientation
  shift := R.shift
  weights := R.weights
  metric := R.metric
  tube_pos := R.tube_pos
  margin_pos := M
  orientation_pos := R.orientation_pos
  shift_nonneg := R.shift_nonneg
  weights_nonneg := R.weights_nonneg

def ActualS1ReceivingPhysicalBlendRoom.withDonorMargin
    {Y : Type*} [TopologicalSpace Y] {N : Set Y} {f : Y→ℝ}
    (R : ActualS1ReceivingPhysicalBlendRoom N f) (m : ℝ) (M : 0<m) :
    ActualS1ReceivingPhysicalBlendRoom N f where
  e := R.e
  K := R.K
  target := R.target
  window := R.window
  price := R.price.withDonorMargin m M
  room := R.room
  g := R.g
  metric := R.metric
  buffered := R.buffered
  paid := R.paid
  vertical := R.vertical
  oriented := R.oriented

set_option maxHeartbeats 11000000 in
/-- Produce the actual smooth transverse height from the
native local convolution receipts and the genuine fixed-clock
overlap prices. The old annular donors are literally unchanged.
The receiver's physical metric, clock tube, and chart are
not picked again after setting the finite cone margin. -/
theorem actualS1_the_genuine_finite_donor_prices_alone_assemble_one_smooth_transverse_height_with_its_actual_receiving_cones
    {Y I J : Type*} [TopologicalSpace Y] [ChartedSpace SpaceModel Y] [IsManifold CutModel ∞ Y]
    (N A : Set Y) (NO : IsOpen N) (AN : A⊆N)
    (S : Finset I) (T : Finset J) (χ : I→Y→ℝ) (f : Y→ℝ)
    (R : J→ActualS1ReceivingPhysicalBlendRoom N f)
    (mass : ∀ y∈N,∑ i∈S,χ i y=1) (positive : ∀ y∈N,∀ i∈S,0≤χ i y)
    (χS : ∀ i∈S,ContMDiffOn CutModel RModel ∞ (χ i) N)
    (χD : ∀ j∈T,∀ x∈(R j).K,∀ i∈S,DifferentiableAt ℝ (χ i∘(R j).e.symm) x)
    (χB : ∀ j∈T,∀ x∈(R j).K,∀ v : SpaceModel,
      (∑ i∈S,|fderiv ℝ (χ i∘(R j).e.symm) x v|)≤(R j).price.weights*‖v‖)
    (Prepared : I→ℝ→(Y→ℝ)→Prop)
    (donor : ∀ i∈S,∀ δ>0,∃ u : Y→ℝ,
      (∀ x∈N,x∈tsupport (χ i)→ContMDiffAt CutModel RModel ∞ u x) ∧
      (∀ x∈A,x∈tsupport (χ i)→u x=f x) ∧ Prepared i δ u)
    (pair : ∀ i∈S,∀ j∈T,∃ a>0,∃ b>0,
      ∀ δ∈Ioc (0:ℝ) a,∀ u : Y→ℝ,Prepared i δ u→
        ∀ x∈(R j).K,(R j).e.symm x∈tsupport (χ i) →
          DifferentiableAt ℝ (u∘(R j).e.symm) x ∧
          |u ((R j).e.symm x)-f ((R j).e.symm x)|≤δ ∧
          ∀ v : ActualS1BlendProduct,
            (R j).g (u ((R j).e.symm x),x) v v≤0→(R j).g (u ((R j).e.symm x),x) v (1,0)<0→
              b*‖v‖≤v.1-fderiv ℝ (u∘(R j).e.symm) x v.2) :
    ∃ μ>0,∀ a>0,∃ w : Y→ℝ,ContMDiffOn CutModel RModel ∞ w N ∧ EqOn w f A ∧
      ∀ j∈T,∀ x∈(R j).K,
        let w' := w∘(R j).e.symm
        |w' x-f ((R j).e.symm x)|≤a∧(w' x,x)∈(R j).room ∧
          ∀ v : ActualS1BlendProduct,‖v‖=1→(R j).g (w' x,x) v v≤0→(R j).g (w' x,x) v (1,0)≤0→
            μ≤v.1-fderiv ℝ w' x v.2 := by
  obtain ⟨m,M,available⟩ :=
    actualS1_one_common_positive_margin_from_the_real_finite_active_pairs_precedes_every_compact_blend_approximation
      N A S T χ f (fun j=>(R j).e) (fun j=>(R j).K) (fun j=>(R j).g) Prepared donor pair
  let R' (j : J) := (R j).withDonorMargin m M
  refine ⟨m/8,div_pos M (by norm_num),?_⟩
  intro a A₁
  exact actualS1_one_true_finite_blend_after_fixing_all_its_receiving_margins_keeps_its_original_annular_height
    N A NO AN S T χ f R' a A₁ mass positive χS χD χB available

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_genuine_finite_donor_prices_alone_assemble_one_smooth_transverse_height_with_its_actual_receiving_cones
