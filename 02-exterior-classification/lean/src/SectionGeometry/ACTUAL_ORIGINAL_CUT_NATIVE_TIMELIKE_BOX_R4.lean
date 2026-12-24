import TOD4_S1_ACTUAL_ORIGINAL_CUT_AUXILIARY_TIMELIKE_BOX_R2
import DOC_ACTUAL_LOCAL_CUT_WRITTEN_GEOMETRY_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Use the actual embedded initial cut and the actual ambient time orientation
to construct one smooth transverse room. The stationary Killing field is not
required to be timelike at the point of the cut. -/
theorem ClassificationInput.actualS1_original_cut_has_native_timelike_box
    (H : ClassificationInput (M:=M) (S:=S)) (x : S) :
    let p := H.cut.inclusion x
    let e := extChartAt CutModel x
    let d := extChartAt STModel p
    let v := chartForward p p (H.timeDirection p)
    ∃ E : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel,
      (0,e x)∈E.source ∧ E (0,e x)=d p ∧
      EqOn E (fun a=>a.1 • v+d (H.cut.inclusion (e.symm a.2))) E.source ∧
      ∀ᶠ y in 𝓝 (e x), (0,y)∈E.source ∧
        d.symm (E (0,y))=H.cut.inclusion (e.symm y) := by
  dsimp only
  let p := H.cut.inclusion x
  let e := extChartAt CutModel x
  let d := extChartAt STModel p
  let f := writtenInExtChartAt CutModel STModel x H.cut.inclusion
  let J : SpaceModel→L[ℝ] SpaceTimeModel := mfderiv CutModel STModel H.cut.inclusion x
  have hx : x∈e.source := mem_extChartAt_source x
  have hp : p∈d.source := mem_extChartAt_source p
  have hU := H.actualLocalCut_written_smooth x
  rcases hU with ⟨U,Z,F⟩
  have Fs : ContDiffAt ℝ ∞ f (e x) := F.contDiffAt (U.mem_nhds Z)
  have hDiff : MDifferentiableAt CutModel STModel H.cut.inclusion x :=
    H.cut.smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hWithin : HasFDerivWithinAt f J (range CutModel) (e x) :=
    hDiff.hasMFDerivAt.2
  have hRange : range CutModel = (univ : Set SpaceModel) := by simp [CutModel]
  have hD : HasFDerivAt f J (e x) := hasFDerivWithinAt_univ.mp (hRange ▸ hWithin)
  have zeroMetric : H.g p (0:TVec p) (0:TVec p)=0 := by
    exact (congrArg (fun L : TVec p→L[ℝ] ℝ=>L 0) (H.g p).map_zero).trans rfl
  let B : SpaceTimeModel→SpaceTimeModel→ℝ := fun a b=>
    H.g p (show TVec p from a) (show TVec p from b)
  have zeroB : B 0 0=0 := zeroMetric
  let t : SpaceTimeModel := show SpaceTimeModel from H.timeDirection p
  let v := chartForward p p (H.timeDirection p)
  have Jread (w : SpaceModel) : chartBackward p p (J w) = (show TVec p from J w) := by
    have H' := chartBackward_forward p p hp (show TVec p from J w)
    change chartBackward p p (mfderiv STModel STModel d p (J w)) = J w at H'
    rw [mfderiv_extChartAt_self (I:=STModel) (x:=p)] at H'
    exact H'
  have Jinj : Injective J := by
    intro u w K
    by_contra N
    have R : u-w≠0 := sub_ne_zero.mpr N
    have V : J (u-w)=0 := by rw [map_sub,K,sub_self]
    have T := H.cut.spacelike x (u-w) R
    change 0 < B (J (u-w)) (J (u-w)) at T
    rw [V,zeroB] at T
    exact (lt_irrefl (0:ℝ)) T
  have vZ : v∉LinearMap.range J.toLinearMap := by
    rintro ⟨w,E⟩
    change J w=v at E
    have Ew : (show TVec p from J w)=H.timeDirection p :=
      (Jread w).symm.trans
        ((congrArg (chartBackward p p) E).trans (chartBackward_forward p p hp _))
    have Et : J w=t := Ew
    have T : B t t < 0 := H.timelike_direction p
    have W : w≠0 := by
      intro W
      rw [←Et,W,map_zero,zeroB] at T
      exact (lt_irrefl (0:ℝ)) T
    have P := H.cut.spacelike x w W
    change 0 < B (J w) (J w) at P
    rw [Et] at P
    exact (not_lt_of_ge P.le T)
  obtain ⟨E,S,G,Y⟩ := Tod4.actualS1_true_cut_with_timelike_auxiliary_column_has_smooth_written_box
    f (e x) Fs J hD v Jinj vZ
  have Ef : E (0,e x)=d p := by
    rw [G S]
    change (0:ℝ) • v+f (e x)=d p
    rw [zero_smul,zero_add]
    change d (H.cut.inclusion (e.symm (e x)))=d p
    rw [e.left_inv hx]
  refine ⟨E,S,Ef,G,?_⟩
  filter_upwards [Y,U.eventually_mem Z] with y hy hyU
  refine ⟨hy.1,?_⟩
  rw [hy.2]
  change d.symm (d (H.cut.inclusion (e.symm y)))=H.cut.inclusion (e.symm y)
  exact d.left_inv hyU.2

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_cut_has_native_timelike_box