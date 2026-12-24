import C30RSeatEndsTheNativeAngularChartOfAnOriginalImmersedPositiveScreenCanBeReadSmoothlyFromItsOwnSpacetimeImageAndRecognizesTheSameAngularSmoothStructureR2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
variable {E V:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
  {C M:Type*}[TopologicalSpace C][ChartedSpace E C][IsManifold 𝓘(ℝ,E) ∞ C]
  [TopologicalSpace M][ChartedSpace V M][IsManifold 𝓘(ℝ,V) ∞ M]
/-- The physical screen itself supplies an ambient reader of each angular chart.
In particular a separately chosen native atlas never has to be declared equal. -/
theorem the_chart_of_an_actual_immersed_original_angular_screen_has_a_smooth_reader_in_its_own_physical_spacetime
  (q:C→M)(x:C)(s:ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ q x)
  (inj:Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,V) q x)):
  ∃read:M→E,ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ read (q x) ∧
    ∀ᶠ y in 𝓝 x,read (q y)=(chartAt E x) y:=by
  let I:=𝓘(ℝ,E); let I':=𝓘(ℝ,V)
  let e:=chartAt E x
  let a:=extChartAt I' (q x)
  let W:=writtenInExtChartAt I I' x q
  have ex:x∈e.source:=mem_chart_source E x
  have wx:W (e x)=a (q x):=by change a (q (e.symm (e x)))=_;rw [e.left_inv ex]
  have sm:ContDiffAt ℝ ∞ W (e x):=by
    have h:=(contMDiffAt_iff_of_mem_source (x:=x) (y:=q x) (mem_chart_source E x) (mem_chart_source V (q x))).mp s
    have center:(extChartAt I x) x=e x:=by simp only [extChartAt_coe,Function.comp_apply,I,modelWithCornersSelf_coe,id_eq,e]
    rw [←center]
    simpa only [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ,W,writtenInExtChartAt,I,I'] using h.2
  have ji:Injective (fderiv ℝ W (e x)):=by
    have eqDer : ∀v:E,mfderiv I I' q x v=fderiv ℝ W (e x) v:=by
      intro v
      rw [(s.mdifferentiableAt (by simp)).mfderiv_abuse]
      simp only [I,I',modelWithCornersSelf_coe,range_id,fderivWithin_univ,W,e]
      rfl
    intro v w same
    apply inj
    exact (eqDer v).trans (same.trans (eqDer w).symm)
  obtain ⟨L,ls,left⟩:=the_true_native_chart_of_a_positive_physical_screen_is_smoothly_read_from_the_immersion_of_that_same_angular_room W (e x) sm ji
  have ls':ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ L (a (q x)):=contMDiffAt_iff_contDiffAt.mpr (wx ▸ ls)
  refine ⟨L ∘ a, ls'.comp (q x) (contMDiffAt_extChartAt (I:=I') (x:=q x)),?_⟩
  have ec:ContinuousAt e x:=e.continuousAt ex
  filter_upwards [e.open_source.mem_nhds ex,ec.tendsto.eventually left] with y hy hl
  change L (a (q (e.symm (e y))))=e y at hl
  rw [e.left_inv hy] at hl
  exact hl
/-- Test a true angular reader through its original immersion; this works equally
for the two different native angle types on either side of an actual overlap. -/
theorem the_native_smoothness_of_an_actual_original_angular_reader_follows_from_the_smoothness_of_its_same_physical_screen_values
  {Z T:Type*}[NormedAddCommGroup Z][NormedSpace ℝ Z][TopologicalSpace T]
  [ChartedSpace Z T][IsManifold 𝓘(ℝ,Z) ∞ T]
  (q:C→M)(x:C)(s:ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ q x)
  (inj:Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,V) q x))
  (u:T→C)(z:T)(hit:u z=x)(uc:ContinuousAt u z)(paid:ContMDiffAt 𝓘(ℝ,Z) 𝓘(ℝ,V) ∞ (q∘u) z):
  ContMDiffAt 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ u z:=by
  obtain ⟨read,ds,eq⟩:=the_chart_of_an_actual_immersed_original_angular_screen_has_a_smooth_reader_in_its_own_physical_spacetime q x s inj
  let e:=chartAt E x
  have eq':(e∘u)=ᶠ[𝓝 z] read∘(q∘u):=by
    have ee:∀ᶠ y in 𝓝 (u z),read (q y)=e y:=by rw [hit];exact eq
    have m:∀ᶠ v in 𝓝 z,read (q (u v))=e (u v):=uc.tendsto.eventually ee
    exact m.mono (fun _ h=>h.symm)
  have der:ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ read ((q∘u) z):=by simpa only [Function.comp_apply,hit] using ds
  have w:ContMDiffAt 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (e∘u) z:=(der.comp z paid).congr_of_eventuallyEq eq'
  have inE:u z∈e.source:=hit.symm ▸ mem_chart_source E x
  have inv:ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm ((e∘u) z):=
    (contMDiffOn_chart_symm (I:=𝓘(ℝ,E)) (x:=x)).contMDiffAt (e.open_target.mem_nhds (e.map_source inE))
  apply (inv.comp z w).congr_of_eventuallyEq
  filter_upwards [uc.tendsto.eventually (e.open_source.mem_nhds inE)] with v hv
  exact (e.left_inv hv).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_chart_of_an_actual_immersed_original_angular_screen_has_a_smooth_reader_in_its_own_physical_spacetime
#print axioms EMClassification.C30RSeatEnds.the_native_smoothness_of_an_actual_original_angular_reader_follows_from_the_smoothness_of_its_same_physical_screen_values
