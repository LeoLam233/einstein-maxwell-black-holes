import TOD2_NORM_HEIGHT_ACTUAL_IMPLICIT_R3
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The original radial graph uses the same scalar trajectory:
the endpoint at sx equals the value at time s of the trajectory
to x. The derivative at a planar endpoint is read on the longer
path to 2x, not by assuming a two-sided derivative at a stop. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 3650
set_option maxHeartbeats 3900000
set_option backward.isDefEq.respectTransparency false
local notation "X" => (ℝ×ℝ)

def polarHeightField (q : X→ℝ→X) (Z : ℝ) (x : X) (t y : ℝ) : ℝ :=
  -(x.1*(q (t • x) (Z+y)).1+x.2*(q (t • x) (Z+y)).2)

theorem polarHeightField_rescale (q : X→ℝ→X) (Z s t y : ℝ) (x : X) :
    polarHeightField q Z (s • x) t y=s*polarHeightField q Z x (s*t) y := by
  unfold polarHeightField
  rw [smul_smul,mul_comm t s]
  change -(s*x.1*(q ((s*t) • x) (Z+y)).1+s*x.2*(q ((s*t) • x) (Z+y)).2)=_
  ring

def TrueRadialHeightPath (q : X→ℝ→X) (Z : ℝ) (x : X) (P : ℝ→ℝ) : Prop :=
  P 0=0 ∧ ∀t∈Icc (0:ℝ) 1,HasDerivAt P (polarHeightField q Z x t (P t)) t

theorem true_height_path_rescale (q : X→ℝ→X) (Z : ℝ) (x : X) (s : ℝ)
    (hs : s∈Icc (0:ℝ) 1) (P : ℝ→ℝ) (hp : TrueRadialHeightPath q Z x P) :
    TrueRadialHeightPath q Z (s • x) (fun t=>P (s*t)) := by
  refine ⟨by simpa only [mul_zero] using hp.1,?_⟩
  intro t ht
  have H : s*t∈Icc (0:ℝ) 1 := ⟨mul_nonneg hs.1 ht.1,
    (mul_le_mul hs.2 ht.2 ht.1 (by norm_num : 0≤(1:ℝ))).trans_eq (one_mul _)⟩
  have v : HasDerivAt (fun a:ℝ=>s*a) s t := by simpa using (hasDerivAt_id' t).const_mul s
  have u : HasDerivAt (P ∘ (fun a:ℝ=>s*a)) (polarHeightField q Z x (s*t) (P (s*t))*s) t :=
    HasDerivAt.comp t (hp.2 (s*t) H) v
  rw [polarHeightField_rescale,mul_comm s]
  exact u

theorem true_height_endpoint_coherence (q : X→ℝ→X) (Z : ℝ) (P : X→ℝ→ℝ)
    (hp : ∀x,TrueRadialHeightPath q Z x (P x))
    (unique : ∀x A B,TrueRadialHeightPath q Z x A→TrueRadialHeightPath q Z x B→A 1=B 1)
    (x : X) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    P (s • x) 1=P x s := by
  have T := unique (s • x) (P (s • x)) (fun t=>P x (s*t)) (hp (s • x))
    (true_height_path_rescale q Z x s hs _ (hp x))
  simpa only [mul_one] using T

theorem true_height_endpoint_radial_derivative (q : X→ℝ→X) (Z : ℝ) (P : X→ℝ→ℝ)
    (hp : ∀x,TrueRadialHeightPath q Z x (P x))
    (unique : ∀x A B,TrueRadialHeightPath q Z x A→TrueRadialHeightPath q Z x B→A 1=B 1)
    (x : X) :
    HasDerivAt (fun s:ℝ=>P (s • x) 1) (polarHeightField q Z x 1 (P x 1)) 1 := by
  let X₂ := (2:ℝ) • x
  have h₁ : (1/2:ℝ)∈Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have v (s : ℝ) : ((s/2):ℝ) • X₂=s • x := by
    dsimp [X₂]
    rw [smul_smul]
    congr 1
    ring
  have near : ∀ᶠ s : ℝ in 𝓝 1,s∈Ioo (0:ℝ) 2 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have eq : (fun s:ℝ=>P X₂ (s/2))=ᶠ[𝓝 1] (fun s:ℝ=>P (s • x) 1) :=
    near.mono (fun s h=>by
      have p : s/2∈Icc (0:ℝ) 1 := ⟨by linarith only [h.1],by linarith only [h.2]⟩
      change P X₂ (s/2)=P (s • x) 1
      rw [←(true_height_endpoint_coherence q Z P hp unique X₂ (s/2) p),v])
  have T := ((hp X₂).2 (1/2) h₁).comp (1:ℝ) ((hasDerivAt_id' (1:ℝ)).div_const 2)
  have D : polarHeightField q Z X₂ (1/2) (P X₂ (1/2))*(1/2)=
      polarHeightField q Z x 1 (P x 1) := by
    rw [←true_height_endpoint_coherence q Z P hp unique X₂ (1/2) h₁,v,one_smul]
    dsimp [X₂]
    rw [polarHeightField_rescale,show (2:ℝ)*(1/2)=1 by norm_num]
    ring
  rw [D] at T
  exact T.congr_of_eventuallyEq eq.symm

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.true_height_path_rescale
#print axioms EMClassification.RadialLiftIVP.true_height_endpoint_coherence
#print axioms EMClassification.RadialLiftIVP.true_height_endpoint_radial_derivative
