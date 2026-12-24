import GEODESIC_ACTUAL_PATH_RESIDUAL_LOCAL_SOLVE_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.GeodesicPath

variable {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- Any continuous local branch of the true residual zero set inherits the
regularity of that residual at a point where the actual integral derivative
is a strict contraction. Nothing about the branch outside that neighborhood
is imposed, and the regularity is on this same branch. -/
theorem actualPathResidual_continuous_branch_contDiffAt
    (K : P →L[ℝ] B) (J : B →L[ℝ] B) (S : B → B)
    (p : P) (u : P → B) (A : B →L[ℝ] B) {n : WithTop ℕ∞} (hn : n ≠ 0)
    (uc : ContinuousAt u p)
    (us : ∀ᶠ x in 𝓝 p, u x = K x + J (S (u x)))
    (hS : HasFDerivAt S A (u p)) (hsmall : ‖J.comp A‖ < 1)
    (hF : ContDiffAt ℝ n (actualPathResidual K J S) (p,u p)) :
    ContDiffAt ℝ n u p := by
  let F := actualPathResidual K J S
  have hDF := actualPathResidual_hasFDerivAt K J S p (u p) A hS hsmall
  let e := hF.toOpenPartialHomeomorph F hDF hn
  let Z (x : P) : P × B := (x,0)
  have res : ∀ᶠ x in 𝓝 p, F (x,u x) = Z x := us.mono (fun x hx=>by
    apply Prod.ext
    · rfl
    · change u x-K x-J (S (u x)) = 0
      calc
        u x-K x-J (S (u x)) = (K x+J (S (u x)))-K x-J (S (u x)) :=
          congrArg (fun v=>v-K x-J (S (u x))) hx
        _ = 0 := by abel)
  have res0 : F (p,u p) = Z p := res.self_of_nhds
  have mem : (p,u p) ∈ e.source := hF.mem_toOpenPartialHomeomorph_source hDF hn
  have path : ∀ᶠ x in 𝓝 p,(x,u x)∈e.source :=
    (continuousAt_id.prodMk uc).tendsto.eventually (e.open_source.mem_nhds mem)
  have hZ : ContDiff ℝ n Z := contDiff_id.prodMk contDiff_const
  have hInv : ContDiffAt ℝ n e.symm (Z p) := res0 ▸ hF.to_localInverse hDF hn
  have smooth : ContDiffAt ℝ n (fun x=>(e.symm (Z x)).2) p :=
    contDiff_snd.contDiffAt.comp p (hInv.comp p hZ.contDiffAt)
  apply smooth.congr_of_eventuallyEq
  filter_upwards [path,res] with x hx hs
  rw [← hs]
  exact congrArg Prod.snd (e.left_inv hx).symm

end EMClassification.GeodesicPath
#print axioms EMClassification.GeodesicPath.actualPathResidual_continuous_branch_contDiffAt
