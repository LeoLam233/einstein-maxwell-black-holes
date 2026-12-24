import C30RSeatEndsTheSameActualPhysicalMetricKeepsItsNondegenerateDiagonalMeanCurvatureBoundInTheTrueQuadrantAndEveryStationaryTranslateOfThatRoomR4
import C30RSeatEndsTheWhollyAttainedCountedAngularComponentHasOneFiniteActualBalancedAtlasAndOnePositiveWidthForAllSharpPhysicalOrdersOfItsSameMetricAndFaradayR4
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][CompactSpace C]

/-- A fixed angular neighborhood at fixed positive width controls the
curvature at all original times in its own translated chart. The chosen
chart need not agree with a chart attached to another marked center. -/
def ActualOriginalTubeUniformTimeLevelCurvature
 (H:ClassificationInput (M:=M) (S:=S))(X:C→E→M)(foot:C→ℝ→C→E):Prop:=
 ∃I:Finset C,∃V:C→Set C,∃δ>0,∃b>0,
 (∀i∈I,IsOpen (V i)) ∧ (∀y,∃i∈I,y∈V i) ∧
 ∀i∈I,∀y∈V i,∀r∈Ioo (0:ℝ) δ,∀s:ℝ,
 let z:=foot i r y;let G:=restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘X i) H.g
  originalDiagonalInverseSquare G z<0 ∧ |originalDiagonalMeanCurvature G z|<b

theorem every_actual_compact_angular_zero_sheet_with_its_own_smooth_two_axis_material_metrics_has_uniform_mean_curvature_at_positive_radius_in_all_its_stationary_translates
 (H:ClassificationInput (M:=M) (S:=S))(X:C→E→M)(foot:C→ℝ→C→E)
 (fc:∀i:C,ContinuousAt (fun z:ℝ×C=>foot i z.1 z.2) (0,i))
 (pos:∀i r y,0<r→0<foot i r y 0 ∧ 0<foot i r y 1)
 (raw:∀i:C,∃G:Cov2,∃U:Set E,IsOpen U ∧ foot i 0 i∈U ∧
   (∀a b,ContDiffOn ℝ ∞ (fun z=>G z a b) U) ∧ (∀z∈U,(G z).det≠0) ∧
   (∀z∈U,0<z 0→0<z 1→G z=restMassActualNativeSpacetimeTensorPull (X i) H.g z) ∧
   originalDiagonalInverseSquare G (foot i 0 i)<0):
 ActualOriginalTubeUniformTimeLevelCurvature H X foot:=by
 classical
 have near(i:C):∃(V:Set C)(δ b:ℝ),IsOpen V ∧ i∈V ∧ 0<δ ∧ 0<b ∧ ∀y∈V,∀r∈Ioo (0:ℝ) δ,∀s:ℝ,
   let G:=restMassActualNativeSpacetimeTensorPull ((H.flow.eval s)∘X i) H.g;let z:=foot i r y
   originalDiagonalInverseSquare G z<0 ∧ |originalDiagonalMeanCurvature G z|<b:=by
  obtain ⟨G,U,uo,ux,sm,nd,phys,tim⟩:=raw i
  obtain ⟨O,oo,ox,_,b,bp,bd⟩:=one_actual_smooth_two_axis_extension_with_timelike_diagonal_at_its_corner_pays_the_true_mean_curvature_bound_for_the_physical_tubes_at_every_stationary_translate H (X i) G U uo _ ux sm nd phys tim
  have nb:∀ᶠ z:ℝ×C in 𝓝 (0,i),foot i z.1 z.2∈O:=(fc i).eventually (oo.mem_nhds ox)
  obtain ⟨I,nh,V,nv,inside⟩:=mem_nhds_prod_iff.mp nb
  obtain ⟨w,wp,small⟩:=Metric.mem_nhds_iff.mp nh
  obtain ⟨W,wv,wo,wi⟩:=mem_nhds_iff.mp nv
  refine ⟨W,w,b,wo,wi,wp,bp,?_⟩
  intro y wy r hr s
  have rI:r∈I:=small (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1] using hr.2)
  have hit:foot i r y∈O:=@inside (r,y) ⟨rI,wv wy⟩
  obtain ⟨a,b'⟩:=pos i r y hr.1
  obtain ⟨tim,_,price⟩:=bd _ hit a b' s
  exact ⟨tim,price⟩
 choose V d b vo vi dp bp pay using near
 obtain ⟨N,cover⟩:=isCompact_univ.elim_finite_subcover V vo (fun x _=>mem_iUnion.mpr ⟨x,vi x⟩)
 have lo(L:Finset C):∃v>0,∀i∈L,v≤d i:=by
  induction L using Finset.induction_on with
  | empty=>exact ⟨1,by norm_num,by simp⟩
  | @insert i L _ ih=>
   obtain ⟨v,vp,below⟩:=ih
   refine ⟨min v (d i),lt_min vp (dp i),?_⟩
   intro x hx;rcases Finset.mem_insert.mp hx with rfl|hl
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (below x hl)
 obtain ⟨δ,δp,sub⟩:=lo N
 let B:=1+∑ i∈N,b i
 have pb:0<B:=by have h:=Finset.sum_nonneg (fun i (_:i∈N)=>(bp i).le);dsimp only [B];linarith
 refine ⟨N,V,δ,δp,B,pb,fun i _=>vo i,?_,?_⟩
 · intro y;obtain ⟨i,h⟩:=mem_iUnion.mp (cover (mem_univ y));obtain ⟨hi,hv⟩:=mem_iUnion.mp h;exact ⟨i,hi,hv⟩
 · intro i hn y hy r hr s z G
   have h: b i≤∑j∈N,b j:=Finset.single_le_sum (fun j _=>(bp j).le) hn
   obtain ⟨neg,bd⟩:=pay i y hy r ⟨hr.1,hr.2.trans_le (sub i hn)⟩ s
   exact ⟨neg,bd.trans_le (by dsimp only [B];linarith)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_actual_compact_angular_zero_sheet_with_its_own_smooth_two_axis_material_metrics_has_uniform_mean_curvature_at_positive_radius_in_all_its_stationary_translates
