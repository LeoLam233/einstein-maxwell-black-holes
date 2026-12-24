import DOC_ACTUAL_LOCAL_CUT_WRITTEN_GEOMETRY_R3
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Abel

open Set
open scoped Manifold ContDiff Topology
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualLocalCut_paths_of_quadBound
    (H : ClassificationInput (M:=M) (S:=S)) (p : S) (ρ C : ℝ)
    (hρ : 0 < ρ) (hC : 0 ≤ C) :
    let e := extChartAt CutModel p
    let B := Metric.closedBall (e p) ρ
    let q : SpaceModel → M := H.cut.inclusion ∘ e.symm
    B ⊆ e.target →
    (∀ u ∈ B, ∀ v : SpaceModel,
      |H.g (q u) (mfderiv 𝓘(ℝ,SpaceModel) STModel q u v)
        (mfderiv 𝓘(ℝ,SpaceModel) STModel q u v)| ≤ C*‖v‖^2) →
    ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ ∃ D : ℝ, 0 ≤ D ∧
      ∀ z ∈ U, ∃ γ : ℝ → S, Continuous γ ∧ γ 0=z ∧ γ 1=p ∧
        (∀ s ∈ Ioo (0:ℝ) 1, MDifferentiableAt RModel CutModel γ s) ∧
        ∀ s ∈ Ioo (0:ℝ) 1, H.g ((H.cut.inclusion ∘ γ) s)
          (velocity (H.cut.inclusion ∘ γ) s) (velocity (H.cut.inclusion ∘ γ) s) ≤ D^2/2 := by
  dsimp only
  intro hB hbound
  let e := extChartAt CutModel p
  let b : SpaceModel := e p
  let B := Metric.closedBall b ρ
  let q : SpaceModel → M := H.cut.inclusion ∘ e.symm
  let U : Set S := e.source ∩ e ⁻¹' Metric.ball b ρ
  have hU : IsOpen U := (continuousOn_extChartAt p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) Metric.isOpen_ball
  have hp : p ∈ U := ⟨mem_extChartAt_source p,Metric.mem_ball_self hρ⟩
  let D := Real.sqrt (2*C)*ρ
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) hρ.le
  refine ⟨U,hU,hp,D,hD,?_⟩
  intro z hz
  let a : SpaceModel := e z
  let v : SpaceModel := b-a
  let T : ℝ → ℝ := fun t => max 0 (min 1 t)
  let A : ℝ → SpaceModel := fun t => a+T t • v
  let γ : ℝ → S := e.symm ∘ A
  have ha : a ∈ B := Metric.ball_subset_closedBall hz.2
  have hb : b ∈ B := Metric.mem_closedBall_self hρ.le
  have hAB (t : ℝ) : A t ∈ B := by
    have h0 : 0 ≤ T t := le_max_left _ _
    have h1 : T t ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hh := (convex_closedBall b ρ) ha hb (sub_nonneg.mpr h1) h0
      (show 1-T t+T t=1 by ring)
    have heq : A t = (1-T t) • a + T t • b := by
      change a + T t • (b-a) = _
      rw [smul_sub,sub_smul,one_smul]
      abel
    rw [heq]
    exact hh
  have hT : Continuous T :=
    (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).max
      ((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).min continuous_id)
  have hA : Continuous A := continuous_const.add (hT.smul continuous_const)
  have hγ : Continuous γ := (continuousOn_extChartAt_symm p).comp_continuous hA
    (fun t => hB (hAB t))
  have hA0 : A 0 = a := by simp [A,T]
  have hA1 : A 1 = b := by simp [A,T,v]
  have hγ0 : γ 0 = z := by
    change e.symm (A 0) = z
    rw [hA0]
    exact e.left_inv hz.1
  have hγ1 : γ 1 = p := by
    change e.symm (A 1) = p
    rw [hA1]
    exact e.left_inv hp.1
  have hAD (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : HasDerivAt A v s := by
    let J : ℝ →L[ℝ] SpaceModel := ContinuousLinearMap.toSpanSingleton ℝ v
    have hJ : HasFDerivAt (fun t : ℝ => a + J t) J s := J.hasFDerivAt.const_add a
    have hJ1 : J (1:ℝ) = v := ContinuousLinearMap.toSpanSingleton_apply_one ℝ v
    have hd := hJ.hasDerivAt
    rw [hJ1] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    change a + max 0 (min 1 t) • v = a + J t
    rw [min_eq_right ht.2.le,max_eq_right ht.1.le]
    rfl
  have hEi (s : ℝ) : MDifferentiableAt 𝓘(ℝ,SpaceModel) CutModel e.symm (A s) := by
    have he : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel 1 e.symm e.target :=
      contMDiffOn_extChartAt_symm p
    exact (he.contMDiffAt ((isOpen_extChartAt_target p).mem_nhds (hB (hAB s)))).mdifferentiableAt (by simp)
  refine ⟨γ, hγ, hγ0, hγ1, ?_, ?_⟩
  · intro s hs
    exact (hEi s).comp s (hAD s hs).differentiableAt.mdifferentiableAt
  · intro s hs
    have hqd : MDifferentiableAt 𝓘(ℝ,SpaceModel) STModel q (A s) :=
      (H.cut.smooth.contMDiffAt.mdifferentiableAt (by simp)).comp (A s) (hEi s)
    have hAS : mfderiv RModel 𝓘(ℝ,SpaceModel) A s (show TangentSpace RModel s from (1:ℝ)) = v := by
      rw [mfderiv_eq_fderiv,(hAD s hs).hasFDerivAt.fderiv]
      exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ v
    have hc := mfderiv_comp s hqd (hAD s hs).differentiableAt.mdifferentiableAt
    have hvel : (show SpaceTimeModel from velocity (H.cut.inclusion ∘ γ) s) =
        (show SpaceTimeModel from mfderiv 𝓘(ℝ,SpaceModel) STModel q (A s) v) := by
      change mfderiv RModel STModel (q ∘ A) s (show TangentSpace RModel s from (1:ℝ)) = _
      rw [hc,ContinuousLinearMap.comp_apply]
      exact congrArg (fun w : SpaceModel => mfderiv 𝓘(ℝ,SpaceModel) STModel q (A s) w) hAS
    have hspeed := (le_abs_self _).trans (hbound (A s) (hAB s) v)
    have hv : ‖v‖ ≤ ρ := by
      have ha' := Metric.mem_closedBall.mp ha
      change ‖b-a‖ ≤ ρ
      simpa only [dist_eq_norm,norm_sub_rev] using ha'
    have hv2 := (sq_le_sq₀ (norm_nonneg v) hρ.le).mpr hv
    have hcap : C*‖v‖^2 ≤ D^2/2 := by
      have hm := mul_le_mul_of_nonneg_left hv2 hC
      have hsqrt := Real.sq_sqrt (show 0 ≤ 2*C by positivity)
      rw [show D^2=(Real.sqrt (2*C))^2*ρ^2 by dsimp [D]; ring,hsqrt]
      nlinarith only [hm]
    change H.g (q (A s)) _ _ ≤ D^2/2
    exact (congrArg₂ (fun u w : SpaceTimeModel => H.g (q (A s)) u w) hvel hvel).le.trans
      (hspeed.trans hcap)

end EMClassification
#print axioms EMClassification.ClassificationInput.actualLocalCut_paths_of_quadBound
