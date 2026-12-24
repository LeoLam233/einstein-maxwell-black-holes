import TOD4_S1_ACTUAL_ORIGINAL_CUT_AUXILIARY_TIMELIKE_BOX_R2
import TOD4_TOD5_S1_ACTUAL_ACTUAL_LOCAL_TEMPORAL_MARGIN_CONSTRUCTS_THE_TRUE_NORMALIZED_VERTICAL_AND_ITS_ORIGINAL_AFFINE_CLOCK

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The initial physical derivative of the genuine joint flow has
identity spatial part and its true initial physical velocity as
second column. This keeps the actual, not an affine replacement,
in the local spacetime product. -/
theorem actualS1_native_vertical_flow_first_jet_has_its_true_observed_clock_column
    (Φ : SpaceTimeModel×ℝ→SpaceTimeModel) (q v : SpaceTimeModel)
    (S : ContDiffAt ℝ ∞ Φ (q,0))
    (Z : (fun x=>Φ (x,(0:ℝ)))=ᶠ[𝓝 q] id)
    (V : HasDerivAt (fun t=>Φ (q,t)) v 0) :
    let A := ContinuousLinearMap.fst ℝ SpaceTimeModel ℝ
    let T := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    let B := ContinuousLinearMap.snd ℝ SpaceTimeModel ℝ
    HasFDerivAt Φ (A+T.comp B) (q,0) := by
  intro A T B
  let L := fderiv ℝ Φ (q,0)
  have LD : HasFDerivAt Φ L (q,0) := (S.differentiableAt (by simp)).hasFDerivAt
  let X : SpaceTimeModel→L[ℝ](SpaceTimeModel×ℝ) := (ContinuousLinearMap.id ℝ SpaceTimeModel).prod 0
  let Y : ℝ→L[ℝ](SpaceTimeModel×ℝ) := (0:ℝ→L[ℝ]SpaceTimeModel).prod (ContinuousLinearMap.id ℝ ℝ)
  have xD : HasFDerivAt (fun x : SpaceTimeModel=>(x,(0:ℝ))) X q :=
    (hasFDerivAt_id q).prodMk (hasFDerivAt_const (c:=(0:ℝ)) q)
  have yD : HasFDerivAt (fun t : ℝ=>(q,t)) Y 0 :=
    (hasFDerivAt_const (c:=q) (0:ℝ)).prodMk (hasFDerivAt_id (0:ℝ))
  have left : L.comp X=ContinuousLinearMap.id ℝ SpaceTimeModel :=
    (LD.comp q xD).unique ((hasFDerivAt_id q).congr_of_eventuallyEq Z)
  have right : L.comp Y=T := (LD.comp 0 yD).unique (show HasFDerivAt _ T 0 from V)
  have E : L=A+T.comp B := by
    apply ContinuousLinearMap.ext
    intro z
    have H : z=X z.1+Y z.2 := by
      apply Prod.ext
      · change z.1=z.1+0
        rw [add_zero]
      · change z.2=0+z.2
        rw [zero_add]
    have l := congrArg (fun a : SpaceTimeModel→L[ℝ]SpaceTimeModel=>a z.1) left
    have r := congrArg (fun a : ℝ→L[ℝ]SpaceTimeModel=>a z.2) right
    change L (X z.1)=z.1 at l
    change L (Y z.2)=z.2 • v at r
    change L z=z.1+z.2 • v
    calc
      L z=L (X z.1+Y z.2) := congrArg L H
      _=z.1+z.2 • v := by rw [map_add,l,r]
  rwa [←E]

/-- A genuine transverse section and the same true normalized
flow produce a real spacetime product box. The first coordinate
can be read back as the same temporal clock plus its value on the
transverse screen. The physical spacelike margin is not inferred
from a local affine substitute. -/
theorem actualS1_true_vertical_flow_straightens_transverse_screen_with_exact_original_clock
    (Φ : SpaceTimeModel×ℝ→SpaceTimeModel) (f : SpaceModel→SpaceTimeModel) (z : SpaceModel)
    (τ : SpaceTimeModel→ℝ) (v : SpaceTimeModel)
    (ΦS : ContDiffAt ℝ ∞ Φ (f z,0)) (fS : ContDiffAt ℝ ∞ f z)
    (Z : (fun x=>Φ (x,(0:ℝ)))=ᶠ[𝓝 (f z)] id)
    (V : HasDerivAt (fun t=>Φ (f z,t)) v 0)
    (J : SpaceModel→L[ℝ] SpaceTimeModel) (Df : HasFDerivAt f J z)
    (Ji : Injective J) (vt : v∉LinearMap.range J.toLinearMap)
    (W : Set (SpaceTimeModel×ℝ)) (Wo : IsOpen W) (qW : (f z,0)∈W)
    (clock : ∀ w∈W,τ (Φ w)=τ w.1+w.2) :
    ∃ E : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel,
      (0,z)∈E.source ∧ f z∈E.target ∧
      (∀ w∈E.source,E w=Φ (f w.2,w.1)∧τ (E w)=τ (f w.2)+w.1) := by
  let F (w : ℝ×SpaceModel) : SpaceTimeModel×ℝ := (f w.2,w.1)
  let P := Φ∘F
  let H := (J.comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)).prod
    (ContinuousLinearMap.fst ℝ ℝ SpaceModel)
  have FD : HasFDerivAt F H (0,z) :=
    (Df.comp (0,z) (ContinuousLinearMap.snd ℝ ℝ SpaceModel).hasFDerivAt).prodMk
      (ContinuousLinearMap.fst ℝ ℝ SpaceModel).hasFDerivAt
  have FS : ContDiffAt ℝ ∞ F (0,z) :=
    (fS.comp (0,z) contDiffAt_snd).prodMk contDiffAt_fst
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let D := ContinuousLinearMap.fst ℝ SpaceTimeModel ℝ+T.comp (ContinuousLinearMap.snd ℝ SpaceTimeModel ℝ)
  have PH : HasFDerivAt P (D.comp H) (0,z) := by
    apply HasFDerivAt.comp (0,z) _ FD
    exact actualS1_native_vertical_flow_first_jet_has_its_true_observed_clock_column Φ (f z) v ΦS Z V
  have PS : ContDiffAt ℝ ∞ P (0,z) := ΦS.comp (0,z) FS
  have inj := actualS1_auxiliary_transverse_time_column_has_injective_same_cut_jet J v Ji vt (D.comp H)
    (fun w=>add_comm _ _)
  have dim : Module.finrank ℝ (ℝ×SpaceModel)=Module.finrank ℝ SpaceTimeModel := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  have sur : Surjective (D.comp H) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(D.comp H).toLinearMap) dim).mp inj
  let c : (ℝ×SpaceModel)≃L[ℝ] SpaceTimeModel :=
    (LinearEquiv.ofBijective (D.comp H).toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have PD : HasFDerivAt P c.toContinuousLinearMap (0,z) := PH
  let E₀ := PS.toOpenPartialHomeomorph P PD (by simp)
  have X : ((0,z):ℝ×SpaceModel)∈E₀.source := PS.mem_toOpenPartialHomeomorph_source PD (by simp)
  obtain ⟨U,UP,Uo,zu⟩ := _root_.mem_nhds_iff.mp (FS.continuousAt.tendsto (Wo.mem_nhds qW))
  let E := E₀.restrOpen U Uo
  have ES : E.source=E₀.source∩U := rfl
  have EZ : ((0,z):ℝ×SpaceModel)∈E.source := by rw [ES]; exact ⟨X,zu⟩
  have read (w : ℝ×SpaceModel) : E w=P w := rfl
  have zval : E (0,z)=f z := by
    change Φ (f z,0)=f z
    exact Z.eq_of_nhds
  refine ⟨E,EZ,?_,fun w W'=>?_⟩
  · rw [←zval]
    exact E.map_source EZ
  · exact ⟨read w,clock (F w) (UP (show w∈E₀.source∩U from ES ▸ W').2)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_vertical_flow_first_jet_has_its_true_observed_clock_column
#print axioms EMClassification.Tod4.actualS1_true_vertical_flow_straightens_transverse_screen_with_exact_original_clock
