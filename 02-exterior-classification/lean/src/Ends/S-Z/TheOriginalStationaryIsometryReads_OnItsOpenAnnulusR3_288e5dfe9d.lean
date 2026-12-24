import C30RSeatEndsTheActualNormalizedAnnularMaterialWriterOfTheChargedEndIsExactlyItsOriginalScaledGaussianWriterInEveryGenuineReceivingChartAfterOneBoundedCorotatingPhaseR2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

local notation "Z" => actualNHSpacetimePhase Y

/-- No hypothetical transverse inverse or angular derivative is needed to
compare material tensors under an original stationary translation. -/
theorem a_genuine_spacetime_writer_intertwining_one_native_time_translation_and_the_original_stationary_isometry_has_identical_metric_and_field_rows_on_both_sides_of_that_translation
 (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(d:E)(s:ℝ)(z:E)
 (eqn:∀ᶠ w in 𝓝 z,X (w+d)=H.flow.eval s (X w)):
 restMassActualNativeSpacetimeTensorPull X H.g (z+d)=restMassActualNativeSpacetimeTensorPull X H.g z ∧
 restMassActualNativeSpacetimeTensorPull X H.F (z+d)=restMassActualNativeSpacetimeTensorPull X H.F z:=by
 let I:=NativeSpaceTimeModel
 let φ:=H.flow.eval s;let ψ:=H.flow.eval (-s)
 let f:=fun w:E=>w+d;let b:=fun w:E=>w-d
 have Fm:MDifferentiable I I f:=(contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const) : ContMDiff I I ∞ f).mdifferentiable (by simp)
 have Bm:MDifferentiable I I b:=(contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const) : ContMDiff I I ∞ b).mdifferentiable (by simp)
 have ph:ContMDiff STModel STModel ∞ φ:=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
 have ps:ContMDiff STModel STModel ∞ ψ:=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
 have co(p:M):ψ (φ p)=p:=by change H.flow.eval (-s) (H.flow.eval s p)=p;rw [←H.flow.add,neg_add_cancel,H.flow.zero]
 have e:X ∘ f=ᶠ[𝓝 z]φ ∘ X:=eqn
 have rev:X=ᶠ[𝓝 z](ψ ∘ (X ∘ f)):=by filter_upwards [eqn] with w hw;change X w=ψ (X (w+d));rw [hw];exact (co _).symm
 have b₀:b (z+d)=z:=add_sub_cancel_right _ _
 have near:Tendsto b (𝓝 (z+d)) (𝓝 z):=by simpa only [b₀] using (Bm (z+d)).continuousAt.tendsto
 have back:X=ᶠ[𝓝 (z+d)](φ ∘ (X ∘ b)):=by
   filter_upwards [near.eventually eqn] with w hw;change X ((w-d)+d)=φ (X (w-d)) at hw;simpa using hw
 by_cases dx:MDifferentiableAt I STModel X z
 · have db:MDifferentiableAt I STModel X (b (z+d)):=b₀.symm ▸ dx
   have dx':MDifferentiableAt I STModel X (z+d):=(((ph _).mdifferentiableAt (by simp)).comp _ (db.comp _ (Bm _))).congr_of_eventuallyEq back
   have fd:mfderiv I I f z=ContinuousLinearMap.id ℝ E:=by rw [mfderiv_eq_fderiv];exact ((hasFDerivAt_id (𝕜:=ℝ) z).add_const d).fderiv
   have same:=e.mfderiv_eq (I:=I) (I':=STModel)
   rw [mfderiv_comp z dx' (Fm _),mfderiv_comp z ((ph _).mdifferentiableAt (by simp)) dx,fd] at same
   have col(u:E):mfderiv I STModel X (z+d) u=mfderiv STModel STModel φ (X z) (mfderiv I STModel X z u):=by exact DFunLike.congr_fun same u
   constructor <;>ext i k
   · change H.g (X (z+d)) _ _=H.g (X z) _ _;rw [col,col,eqn.self_of_nhds];exact ((H.metric_stationary s).2 (X z) _ _).symm
   · change H.F (X (z+d)) _ _=H.F (X z) _ _;rw [col,col,eqn.self_of_nhds];exact ((H.field_stationary s).2 (X z) _ _).symm
 · have dx':¬MDifferentiableAt I STModel X (z+d):=by
     intro a;apply dx;exact (((ps _).mdifferentiableAt (by simp)).comp z (a.comp z (Fm z))).congr_of_eventuallyEq rev
   have q:mfderiv I STModel X z=0:=mfderiv_zero_of_not_mdifferentiableAt dx
   have q':mfderiv I STModel X (z+d)=0:=mfderiv_zero_of_not_mdifferentiableAt dx'
   constructor <;>ext i k
   · change H.g (X (z+d)) (mfderiv I STModel X (z+d) (eAxis i)) (mfderiv I STModel X (z+d) (eAxis k))=H.g (X z) (mfderiv I STModel X z (eAxis i)) (mfderiv I STModel X z (eAxis k))
     rw [q,q'];simp
   · change H.F (X (z+d)) (mfderiv I STModel X (z+d) (eAxis i)) (mfderiv I STModel X (z+d) (eAxis k))=H.F (X z) (mfderiv I STModel X z (eAxis i)) (mfderiv I STModel X z (eAxis k))
     rw [q,q'];simp

/-- Derivative periodicity is local on the positive annulus and follows
from the actual germ even when the scalar is only defined by a chart. -/
theorem all_native_ordinary_words_of_a_scalar_preserve_a_genuine_time_translation_if_its_values_do_on_the_original_open_room
 (U:Set E)(uo:IsOpen U)(f:E→ℝ)(d:E)(eqn:∀z∈U,f (z+d)=f z)(I:List Ix4):
 ∀z∈U,gncActualOrdinaryWord I f (z+d)=gncActualOrdinaryWord I f z:=by
 induction I with
 | nil=>exact eqn
 | cons i I ih=>
   intro z hz
   let g:=gncActualOrdinaryWord I f
   have ge:(fun w:E=>g (w+d))=ᶠ[𝓝 z]g:=by filter_upwards [uo.mem_nhds hz] with w hw;exact ih w hw
   change fderiv ℝ g (z+d) (eAxis i)=fderiv ℝ g z (eAxis i)
   rw [←fderiv_comp_add_right (f:=g) (x:=z) d];exact DFunLike.congr_fun ge.fderiv_eq _
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_genuine_spacetime_writer_intertwining_one_native_time_translation_and_the_original_stationary_isometry_has_identical_metric_and_field_rows_on_both_sides_of_that_translation
#print axioms EMClassification.C30RSeatEnds.all_native_ordinary_words_of_a_scalar_preserve_a_genuine_time_translation_if_its_values_do_on_the_original_open_room
