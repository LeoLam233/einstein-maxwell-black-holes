import TOD2_NORM_ORIGINAL_INVERSE_ASYMPTOTIC_FRAME
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Work on the actual LOWER components of T. Their true
moving cone uses h⁻¹, so no pointwise flatness premise
or coordinate raising after the limit is necessary. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped BigOperators Matrix Topology ContDiff Manifold
noncomputable section
set_option maxRecDepth 4240
set_option maxHeartbeats 2150000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

def normOriginalLowerConePair (k : Matrix Ix3 Ix3 ℝ) (z : Ix4→ℝ) : ℝ :=
  -z 0*z 0+∑i:Ix3,∑j:Ix3,k i j*z i.succ*z j.succ

theorem norm_original_Lorentz_pair_in_lower_cut_components
    (G : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (N W : F)
    (M : MetricConnectionAt G (j x))
    (hN : chartB G (j x) N N= -1) (orth : ∀u,chartB G (j x) N (fderiv ℝ j x u)=0)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (inv : IsUnit (h x).det) :
    let e : Ix4→F := Fin.cases N (fun i=>(fderiv ℝ j x) (endUnitAxis i))
    let q := fun a=>chartB G (j x) W (e a)
    chartB G (j x) W W=normOriginalLowerConePair (h x)⁻¹ q := by
  intro e q
  let g := chartB G (j x)
  let J := fderiv ℝ j x
  let v := normCutRaisedTangential G j h x W
  have V : W=(-q 0) • N+J v := norm_original_frame_raise_actual_components G j h x N W M hN orth eh inv
  have tang : g W (J v)=∑i:Ix3,v i*q i.succ := by
    let P := (g W).comp J
    have out := congrArg P (sum_smul_endUnitAxis v).symm
    simp only [map_sum,map_smul,smul_eq_mul] at out
    exact out
  calc
    _ = g W ((-q 0) • N+J v) := congrArg (g W) V
    _ = -q 0*q 0+g W (J v) := by simp only [map_add,map_smul,smul_eq_mul];rfl
    _ = _ := by
      rw [tang]
      unfold normOriginalLowerConePair
      apply congrArg (fun r:ℝ=> -q 0*q 0+r)
      apply Finset.sum_congr rfl
      intro i _
      have row : v i=∑j:Ix3,((h x)⁻¹) i j*q j.succ := rfl
      rw [row,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _=>by ring)

theorem norm_actual_lower_cone_scale
    (h : Matrix Ix3 Ix3 ℝ) (v : Ix4→ℝ) (r : ℝ) :
    normOriginalLowerConePair h (r • v)=r^2*normOriginalLowerConePair h v := by
  unfold normOriginalLowerConePair
  simp only [Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun j _=>by ring)

theorem norm_actual_lower_cone_at_flat_limit
    (h : ℝ→Matrix Ix3 Ix3 ℝ) (X : ℝ→Ix4→ℝ) (z : Ix4→ℝ)
    (h0 : ∀i j,Tendsto (fun r=>h r i j) atTop (𝓝 (if i=j then 1 else 0)))
    (lim : Tendsto X atTop (𝓝 z))
    (actual : ∀ᶠ r in atTop,X r 0≤0 ∧ normOriginalLowerConePair (h r) (X r)≤0) :
    z 0≤0 ∧ (∑i:Ix3,(z i.succ)^2)≤(z 0)^2 := by
  have comp (i : Ix4) : Tendsto (fun r=>X r i) atTop (𝓝 (z i)) :=
    (continuous_apply i).continuousAt.tendsto.comp lim
  have g : Tendsto (fun r=>normOriginalLowerConePair (h r) (X r)) atTop
      (𝓝 (normOriginalLowerConePair (fun i j=>if i=j then 1 else 0) z)) := by
    unfold normOriginalLowerConePair
    exact ((comp 0).neg.mul (comp 0)).add
      (tendsto_finsetSum _ (fun i _=> tendsto_finsetSum _
        (fun j _=>((h0 i j).mul (comp i.succ)).mul (comp j.succ))))
  have u := le_of_tendsto g (actual.mono (fun _ h=>h.2))
  have eq : normOriginalLowerConePair (fun i j=>if i=j then 1 else 0) z=
    -(z 0)^2+∑i:Ix3,(z i.succ)^2 := by
    unfold normOriginalLowerConePair
    simp [ite_mul,pow_two]
  rw [eq] at u
  exact ⟨le_of_tendsto (comp 0) (actual.mono (fun _ h=>h.1)), by linarith only [u]⟩

theorem norm_actual_opposite_lower_causal_vectors_zero (z : Ix4→ℝ)
    (pos : z 0≤0 ∧ (∑i:Ix3,(z i.succ)^2)≤(z 0)^2)
    (neg : (-z) 0≤0 ∧ (∑i:Ix3,((-z) i.succ)^2)≤((-z) 0)^2) :
    z=0 := by
  have z0 : z 0=0 := by
    have q : -(z 0)≤0 := neg.1
    linarith only [pos.1,q]
  ext i
  induction i using Fin.cases with
  | zero => exact z0
  | succ i =>
    have B := Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset Ix3))=>sq_nonneg (z j.succ))
      (Finset.mem_univ i)
    have e : (z i.succ)^2≤0 := by
      have G := pos.2
      rw [z0,zero_pow (by decide : 2≠0)] at G
      exact B.trans G
    change z i.succ=0
    nlinarith only [e,sq_nonneg (z i.succ)]

end
end EMClassification
#print axioms EMClassification.norm_original_Lorentz_pair_in_lower_cut_components
#print axioms EMClassification.norm_actual_lower_cone_at_flat_limit
#print axioms EMClassification.norm_actual_opposite_lower_causal_vectors_zero

