import C30RSeatEndsActualClockExponentialRoom
open Set Function Filter Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]

/-- Read a written number or vector back in the SAME physical Hausdorff chart.
The germ of membership in the source is essential: a written map continuous
through a chart with an arbitrary extension need not define a continuous
physical map without it. -/
theorem a_written_reading_continuous_in_one_true_chart_with_its_own_physical_source_germ_is_jointly_continuous_in_spacetime
    {X:Type*}[TopologicalSpace X](p:M)(J:X→M)(x:X)
    (inside:∀ᶠ y in 𝓝 x,J y∈(extChartAt STModel p).source)
    (written:ContinuousAt ((extChartAt STModel p)∘J) x):ContinuousAt J x:=by
  let e:=extChartAt STModel p
  let f:=e∘J
  have a:J x∈e.source:=inside.self_of_nhds
  have b:f x∈e.target:=e.map_source a
  have ei:ContMDiffAt STModel STModel ∞ e.symm (f x):=(contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds b)
  have germ:J=ᶠ[𝓝 x]e.symm∘f:=inside.mono (fun y hy=>(e.left_inv hy).symm)
  exact (ei.continuousAt.comp written).congr_of_eventuallyEq germ

/-- In particular the future-velocity test is performed on the actual original
worldline. No abstract parametrization is substituted for the spacetime
derivative of its own logarithmic clock. -/
theorem an_actual_spacetime_curve_in_one_open_written_clock_room_has_the_same_original_velocity_as_read_back_from_its_written_derivative
    (p:M)(J:ℝ→M)(t:ℝ)(v:SpaceTimeModel)
    (inside:∀ᶠ s in 𝓝 t,J s∈(extChartAt STModel p).source)
    (written:HasDerivAt ((extChartAt STModel p)∘J) v t):
    MDifferentiableAt RModel STModel J t ∧
    (mfderiv RModel STModel J t (1:ℝ):SpaceTimeModel)=chartBackward p (J t) v:=by
  let e:=extChartAt STModel p
  let f:=e∘J
  have a:J t∈e.source:=inside.self_of_nhds
  have w:MDifferentiableAt RModel STModel f t:=mdifferentiableAt_iff_differentiableAt.mpr written.differentiableAt
  have ei:ContMDiffAt STModel STModel ∞ e.symm (f t):=(contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source a))
  have germ:J=ᶠ[𝓝 t]e.symm∘f:=inside.mono (fun y hy=>(e.left_inv hy).symm)
  have m:MDifferentiableAt RModel STModel J t:=((ei.mdifferentiableAt (by simp)).comp t w).congr_of_eventuallyEq germ
  have es:ContMDiffAt STModel STModel ∞ e (J t):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using a)
  have fr:=mfderiv_comp_apply t (es.mdifferentiableAt (by simp)) m (1:ℝ)
  rw [mfderiv_eq_fderiv] at fr
  have value:fderiv ℝ f t (1:ℝ)=v:=written.deriv
  have eq:chartForward p (J t) (mfderiv RModel STModel J t (1:ℝ))=v:=fr.symm.trans value
  exact ⟨m,(chartBackward_forward p (J t) a _).symm.trans (congrArg (chartBackward p (J t)) eq)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_actual_spacetime_curve_in_one_open_written_clock_room_has_the_same_original_velocity_as_read_back_from_its_written_derivative
