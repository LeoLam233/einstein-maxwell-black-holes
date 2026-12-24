import INPUT_FOUNDATION
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Actual pairing readback after chart pullback by the same chart inverse
mfderiv, with two continuous coordinate slots. Uses the original
`SmoothTwoTensor` field only on its stated target, not ambient continuity of
an arbitrarily trivialized tangent bundle. -/
theorem actualChartPairing_continuousOn (g : MetricField M) (hg : SmoothTwoTensor g)
    (p : M) (z w v : ℝ → SpaceTimeModel) (s : Set ℝ)
    (hz : ContinuousOn z s) (hmap : Set.MapsTo z s (extChartAt STModel p).target)
    (hw : ContinuousOn w s) (hv : ContinuousOn v s) :
    let e := extChartAt STModel p
    ContinuousOn (fun t => g (e.symm (z t))
      (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (z t) (w t))
      (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (z t) (v t))) s := by
  let e := extChartAt STModel p
  let b (i : Fin 4) : SpaceTimeModel := EuclideanSpace.basisFun (Fin 4) ℝ i
  let coef (i j : Fin 4) (y : SpaceTimeModel) :=
    g (e.symm y) (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm y (b i))
      (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm y (b j))
  have hcoef (i j) : ContinuousOn (coef i j ∘ z) s :=
    ((hg p (b i) (b j)).continuousOn).comp hz hmap
  have hwi (i : Fin 4) : ContinuousOn (fun t => w t i) s :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp_continuousOn hw
  have hvj (j : Fin 4) : ContinuousOn (fun t => v t j) s :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).comp_continuousOn hv
  have hsum : ContinuousOn (fun t => ∑ i : Fin 4, ∑ j : Fin 4, (w t i * v t j) * coef i j (z t)) s := by
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hwi i).mul (hvj j)).mul (hcoef i j)
  have decomp (u : SpaceTimeModel) : (∑ i : Fin 4, u i • b i) = u := by
    simpa only [b,EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr u
  change ContinuousOn (fun t => g (e.symm (z t))
      (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (z t) (w t))
      (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (z t) (v t))) s
  refine hsum.congr ?_
  intro t _
  let J : SpaceTimeModel →L[ℝ] TVec (e.symm (z t)) :=
    mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (z t)
  change g (e.symm (z t)) (J (w t)) (J (v t)) =
    (∑ i : Fin 4, ∑ j : Fin 4, (w t i * v t j)*g (e.symm (z t)) (J (b i)) (J (b j)))
  let G := g (e.symm (z t))
  let L : SpaceTimeModel →ₗ[ℝ] (SpaceTimeModel →ₗ[ℝ] ℝ) :=
    { toFun := fun u => (G (J u)).toLinearMap.comp J.toLinearMap
      map_add' := by
        intro u v
        ext q
        change G (J (u + v)) (J q) = G (J u) (J q) + G (J v) (J q)
        rw [map_add J]
        exact congrArg (fun m : TVec (e.symm (z t)) →L[ℝ] ℝ => m (J q))
          (map_add G (J u) (J v))
      map_smul' := by
        intro k u
        ext q
        change G (J (k • u)) (J q) = k • G (J u) (J q)
        rw [map_smul J]
        exact congrArg (fun m : TVec (e.symm (z t)) →L[ℝ] ℝ => m (J q))
          (map_smul G k (J u)) }
  have hleft (q : SpaceTimeModel) : L (w t) q = ∑ i : Fin 4, w t i * L (b i) q := calc
    L (w t) q = L (∑ i : Fin 4, w t i • b i) q :=
      congrArg (fun x => L x q) (decomp (w t)).symm
    _ = ∑ i : Fin 4, w t i * L (b i) q := by
      let ev : (SpaceTimeModel →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun a => a q
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      change (ev.comp L) (∑ i : Fin 4, w t i • b i) =
        ∑ i : Fin 4, w t i * (ev.comp L) (b i)
      rw [map_sum (ev.comp L)]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact map_smul (ev.comp L) (w t i) (b i)
  have hright (q : SpaceTimeModel) : L q (v t) = ∑ j : Fin 4, v t j * L q (b j) := calc
    L q (v t) = L q (∑ j : Fin 4, v t j • b j) := congrArg (L q) (decomp (v t)).symm
    _ = ∑ j : Fin 4, v t j * L q (b j) := by
      simp only [map_sum, map_smul, smul_eq_mul]
  change L (w t) (v t) = ∑ i : Fin 4, ∑ j : Fin 4, (w t i * v t j) * L (b i) (b j)
  rw [hleft]
  simp_rw [hright, Finset.mul_sum, ← mul_assoc]

end EMClassification

#print axioms EMClassification.actualChartPairing_continuousOn
