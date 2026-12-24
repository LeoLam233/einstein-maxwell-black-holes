import TOD4_TOD5_S1_ACTUAL_TRULY_SMOOTH_FORWARD_RETURN_CHARTS_HAVE_MUTUALLY_INVERSE_NATIVE_JETS
import TOD4_TOD5_S1_ACTUAL_TRUE_SIGNED_NATIVE_FLOW_INVERSE_IS_ONE_PHYSICAL_LOCAL_SMOOTH_DIFFEO_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

set_option maxHeartbeats 2100000 in
/-- An actual local open forward/return diffeomorphism has an
invertible true native jet in any two original charts containing
its source event and actual image. This supplies the exact
closed-side first jet for the eventual one-map thickening. -/
theorem actualS1_genuine_ambient_return_chart_has_invertible_true_native_coordinate_jet
    (E : OpenPartialHomeomorph M M)
    (FS : ContMDiffOn STModel STModel ∞ E E.source)
    (GS : ContMDiffOn STModel STModel ∞ E.symm E.target)
    (p q x : M) (X : x∈E.source) (P : x∈(extChartAt STModel p).source)
    (Q : E x∈(extChartAt STModel q).source) :
    let e := extChartAt STModel p
    let f := extChartAt STModel q
    let F : SpaceTimeModel→SpaceTimeModel := f∘E∘e.symm
    let G : SpaceTimeModel→SpaceTimeModel := e∘E.symm∘f.symm
    ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      HasFDerivAt F J.toContinuousLinearMap (e x) ∧
      HasFDerivAt G J.symm.toContinuousLinearMap (f (E x)) := by
  intro e f F G
  let z := e x
  let w := f (E x)
  have zp : z∈e.target := e.map_source P
  have wq : w∈f.target := f.map_source Q
  have xE : E x∈E.target := E.map_source X
  have eS : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) STModel ∞ e.symm z := (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds zp)
  have fS : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) STModel ∞ f.symm w := (contMDiffOn_extChartAt_symm q).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds wq)
  have ex : e.symm z=x := e.left_inv P
  have fx : f.symm w=E x := f.left_inv Q
  have R : F z=w := by change f (E (e.symm z))=f (E x); rw [ex]
  have S : G w=z := by change e (E.symm (f.symm w))=e x; rw [fx,E.left_inv X]
  have F' : ContMDiffAt STModel STModel ∞ E (e.symm z) :=
    ex.symm ▸ (FS.contMDiffAt (E.open_source.mem_nhds X))
  have G' : ContMDiffAt STModel STModel ∞ E.symm (f.symm w) :=
    fx.symm ▸ (GS.contMDiffAt (E.open_target.mem_nhds xE))
  have rdF : ContMDiffAt STModel STModel ∞ f (E (e.symm z)) := by
    rw [ex]
    exact contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using Q)
  have rdG : ContMDiffAt STModel STModel ∞ e (E.symm (f.symm w)) := by
    rw [fx,E.left_inv X]
    exact contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using P)
  have FD : DifferentiableAt ℝ F z := (contMDiffAt_iff_contDiffAt.mp (rdF.comp z (F'.comp z eS))).differentiableAt (by simp)
  have GD : DifferentiableAt ℝ G w := (contMDiffAt_iff_contDiffAt.mp (rdG.comp w (G'.comp w fS))).differentiableAt (by simp)
  have Ez : ∀ᶠ y in 𝓝 z,e.symm y∈E.source := by
    apply eS.continuousAt.tendsto.eventually
    rw [ex]
    exact E.open_source.eventually_mem X
  have Fz : ∀ᶠ y in 𝓝 z,E (e.symm y)∈f.source := by
    apply (F'.continuousAt.comp eS.continuousAt).tendsto.eventually
    change f.source∈𝓝 (E (e.symm z))
    rw [ex]
    exact (isOpen_extChartAt_source q).eventually_mem Q
  have Fs : ∀ᶠ y in 𝓝 w,f.symm y∈E.target := by
    apply fS.continuousAt.tendsto.eventually
    rw [fx]
    exact E.open_target.eventually_mem xE
  have Es : ∀ᶠ y in 𝓝 w,E.symm (f.symm y)∈e.source := by
    apply (G'.continuousAt.comp fS.continuousAt).tendsto.eventually
    change e.source∈𝓝 (E.symm (f.symm w))
    rw [fx,E.left_inv X]
    exact (isOpen_extChartAt_source p).eventually_mem P
  have GF : G∘F=ᶠ[𝓝 z] id := by
    filter_upwards [Ez,Fz,(isOpen_extChartAt_target p).eventually_mem zp] with y A B C
    change e (E.symm (f.symm (f (E (e.symm y)))))=y
    rw [f.left_inv B,E.left_inv A,e.right_inv C]
  have FG : F∘G=ᶠ[𝓝 (F z)] id := by
    rw [R]
    filter_upwards [Fs,Es,(isOpen_extChartAt_target q).eventually_mem wq] with y A B C
    change f (E (e.symm (e (E.symm (f.symm y)))))=y
    rw [e.left_inv B,E.right_inv A,f.right_inv C]
  obtain ⟨K,KD,KE⟩ := actualS1_two_smooth_true_return_maps_have_inverse_frechet_jets F G z FD
    (by rw [R]; exact GD) (by rw [R]; exact S) GF FG
  refine ⟨K,KD,?_⟩
  rw [KE,R]
  exact GD.hasFDerivAt

end
end EMClassification
#print axioms EMClassification.actualS1_genuine_ambient_return_chart_has_invertible_true_native_coordinate_jet
