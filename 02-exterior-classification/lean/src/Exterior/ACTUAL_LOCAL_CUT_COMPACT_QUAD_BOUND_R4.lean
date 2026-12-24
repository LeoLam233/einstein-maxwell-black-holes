import DOC_ACTUAL_LOCAL_CUT_WRITTEN_GEOMETRY_R3
import DOC_SWEEP_COMPACT_DOMINANCE_R3
import CHRONOLOGY_LOCAL_ENDPOINT_ARITHMETIC_R2
import Mathlib.Tactic.Ring

open Set
open scoped Manifold ContDiff BigOperators
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualLocalCut_compactQuadBound
    (H : ClassificationInput (M:=M) (S:=S)) (p : S) :
    let e := extChartAt CutModel p
    let q : SpaceModel → M := H.cut.inclusion ∘ e.symm
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ Metric.closedBall (e p) ρ ⊆ e.target ∧
      ∀ z ∈ Metric.closedBall (e p) ρ, ∀ v : SpaceModel,
        |H.g (q z) (mfderiv 𝓘(ℝ,SpaceModel) STModel q z v)
          (mfderiv 𝓘(ℝ,SpaceModel) STModel q z v)| ≤ C*‖v‖^2 := by
  let e := extChartAt CutModel p
  let d := extChartAt STModel (H.cut.inclusion p)
  let q : SpaceModel → M := H.cut.inclusion ∘ e.symm
  let U : Set SpaceModel := e.target ∩ q ⁻¹' d.source
  let ψ : SpaceModel → SpaceTimeModel := d ∘ q
  have hdata : IsOpen U ∧ e p ∈ U ∧ ContDiffOn ℝ ∞ ψ U :=
    H.actualLocalCut_written_smooth p
  obtain ⟨hU,hp,hψ⟩ := hdata
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU (e p) hp
  let ρ := r/2
  have hρ : 0 < ρ := half_pos hr
  let B : Set SpaceModel := Metric.closedBall (e p) ρ
  have hBU : B ⊆ U := fun z hz => hrU (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr)))
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBne : B.Nonempty := ⟨e p,Metric.mem_closedBall_self hρ.le⟩
  let b (i : Fin 4) : SpaceTimeModel := EuclideanSpace.basisFun (Fin 4) ℝ i
  let J (y : SpaceTimeModel) := mfderiv 𝓘(ℝ,SpaceTimeModel) STModel d.symm y
  let cp (i j : Fin 4) (y : SpaceTimeModel) := H.g (d.symm y) (J y (b i)) (J y (b j))
  let price : Option (Fin 4 × Fin 4) → SpaceModel → ℝ
    | none => fun z => ‖fderiv ℝ ψ z‖
    | some ij => fun z => |cp ij.1 ij.2 (ψ z)|
  have hfder : ContinuousOn (fderiv ℝ ψ) B :=
    (hψ.continuousOn_fderiv_of_isOpen hU (by simp)).mono hBU
  have hprice : ∀ k, ContinuousOn (price k) B := by
    intro k
    cases k with
    | none => exact hfder.norm
    | some ij =>
      exact ((H.g_smooth (H.cut.inclusion p) (b ij.1) (b ij.2)).continuousOn.comp
        (hψ.continuousOn.mono hBU) (fun z hz => d.map_source (hBU hz).2)).abs
  obtain ⟨_,C,_,_,hC,_,_,hBound⟩ := farCompactDominationControls hB hBne
    (fun _ => (1:ℝ)) price continuous_const.continuousOn hprice (fun _ _ => by norm_num)
  have hCpos : 0 ≤ (16 : ℝ) * C ^ 3 := by positivity
  refine ⟨ρ, (16 : ℝ) * C ^ 3, hρ, hCpos, (fun z hz => (hBU hz).1), ?_⟩
  intro z hz v
  let w : SpaceTimeModel := fderiv ℝ ψ z v
  let G : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ := H.g (d.symm (ψ z))
  let K : SpaceTimeModel →L[ℝ] SpaceTimeModel := J (ψ z)
  have hlin (f : SpaceTimeModel →ₗ[ℝ] ℝ) (u : SpaceTimeModel) :
      f u = ∑ i : Fin 4, u i * f (b i) := by
    have he : (∑ i : Fin 4, u i • b i) = u := by
      simpa only [b,EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr u
    calc
      f u = f (∑ i : Fin 4, u i • b i) := congrArg f he.symm
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]
  let F : SpaceTimeModel →ₗ[ℝ] ℝ :=
    { toFun := fun u => G (K u) (K w)
      map_add' := by intro a b; simp only [map_add,add_apply]
      map_smul' := by
        intro a b
        simp only [map_smul,smul_apply]
        rfl }
  have hr (u : SpaceTimeModel) : G (K u) (K w) =
      ∑ j : Fin 4, w j * G (K u) (K (b j)) :=
    hlin ((G (K u)).toLinearMap.comp K.toLinearMap) w
  have hleft : G (K w) (K w) = ∑ i : Fin 4, w i*G (K (b i)) (K w) := hlin F w
  have hexp : G (K w) (K w) = ∑ i : Fin 4, ∑ j : Fin 4, cp i j (ψ z)*w i*w j := by
    rw [hleft]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hr,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by change _ = G (K (b i)) (K (b j))*w i*w j; ring)
  have hw : ‖w‖ ≤ C*‖v‖ :=
    ((fderiv ℝ ψ z).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hBound.2 none z hz) (norm_nonneg _))
  have hcoord (i : Fin 4) : |w i| ≤ C*‖v‖ := by
    have hh : |w i| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w i
    exact hh.trans hw
  have hsum := chronologyCoefficientPairingBound (fun i j => cp i j (ψ z))
    (fun i => w i) (fun i => w i) C (C*‖v‖) (C*‖v‖) hC (mul_nonneg hC (norm_nonneg _))
    (fun i j => hBound.2 (some (i,j)) z hz) hcoord hcoord
  let N : ℝ := ‖v‖
  have hnum : (4 : ℝ) * (4 * (C * (C * N) * (C * N))) =
      (16 * C ^ 3) * N ^ 2 := by ring
  have hbnd : |G (K w) (K w)| ≤ (16 * C ^ 3) * N ^ 2 := by
    rw [hexp]
    exact (show _ ≤ (4 : ℝ) * (4 * (C * (C * N) * (C * N))) from hsum).trans_eq hnum
  let u : SpaceTimeModel := mfderiv 𝓘(ℝ,SpaceModel) STModel q z v
  have hvel : (show SpaceTimeModel from K w) = u :=
    H.actualLocalCut_written_deriv p z v (hBU hz).1 (hBU hz).2
  have he : G (K w) (K w) = H.g (q z) u u :=
    (congrArg₂ (fun a b : SpaceTimeModel => H.g (d.symm (ψ z)) a b) hvel hvel).trans
      (congrArg (fun x : M => H.g x u u) (d.left_inv (hBU hz).2))
  rw [he] at hbnd
  exact hbnd
end EMClassification

#print axioms EMClassification.ClassificationInput.actualLocalCut_compactQuadBound
