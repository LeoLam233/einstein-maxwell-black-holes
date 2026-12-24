import TOD6_HORIZON_UNIFORM_ELLIPTIC
import TOD6_HORIZON_FULL_HORIZONTAL_PHYSICAL_FLUX_R2

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

theorem horizon_appendix_symbol_uniform
    (G : Cov2) {K : Set (SpaceModel × ℝ)} (hK : IsCompact K)
    (hA : ∀ i j, ContinuousOn (fun Q : SpaceModel × ℝ => horizonPhysicalGraphA G Q.1 i Q.2 j) K)
    (hPos : ∀ Q ∈ K, ∀ a : SpaceModel, a ≠ 0 →
      0 < ∑ i : Fin 3,(∑ j : Fin 3,horizonPhysicalGraphA G Q.1 i Q.2 j*a j)*a i) :
    ∃ c > (0:ℝ), ∀ Q ∈ K, ∀ a : SpaceModel,
      c*‖a‖^2 ≤ ∑ i : Fin 3,(∑ j : Fin 3,horizonPhysicalGraphA G Q.1 i Q.2 j*a j)*a i := by
  let q := fun P : (SpaceModel × ℝ) × SpaceModel =>
    ∑ i : Fin 3,(∑ j : Fin 3,horizonPhysicalGraphA G P.1.1 i P.1.2 j*P.2 j)*P.2 i
  let U := K ×ˢ Metric.sphere (0:SpaceModel) 1
  have hP (i : Fin 3) : ContinuousOn (fun P : (SpaceModel × ℝ) × SpaceModel => P.2 i) U :=
    ((show SpaceModel →L[ℝ] ℝ from PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).continuous.comp continuous_snd).continuousOn
  have hAC (i j : Fin 3) : ContinuousOn
      (fun P : (SpaceModel × ℝ) × SpaceModel => horizonPhysicalGraphA G P.1.1 i P.1.2 j) U :=
    (hA i j).comp continuous_fst.continuousOn (fun _ hy => hy.1)
  have hq : ContinuousOn q U := by
    apply continuousOn_finsetSum _ fun i _ => ?_
    exact (continuousOn_finsetSum _ fun j _ => (hAC i j).mul (hP j)).mul (hP i)
  refine horizon_graph_uniform_positive_on_compact hK q hq (fun Q hQ a ha => hPos Q hQ a ?_) ?_
  · intro e
    rw [e,norm_zero] at ha
    norm_num at ha
  · intro Q hQ t a
    simp only [q]
    calc
      _ = ∑ i : Fin 3, t^2 * ((∑ j : Fin 3,horizonPhysicalGraphA G Q.1 i Q.2 j*a j)*a i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [PiLp.smul_apply,smul_eq_mul]
        have h (j : Fin 3) : horizonPhysicalGraphA G Q.1 i Q.2 j*(t*a j) =
            t*(horizonPhysicalGraphA G Q.1 i Q.2 j*a j) := by ring
        simp_rw [h,← Finset.mul_sum]
        ring
      _ = _ := (Finset.mul_sum _ _ _).symm

end
end EMClassification
#print axioms EMClassification.horizon_appendix_symbol_uniform
