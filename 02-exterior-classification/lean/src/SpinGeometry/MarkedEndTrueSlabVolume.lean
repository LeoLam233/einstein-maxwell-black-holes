import C30RSeatSpin.OriginalGraphDiracMetric
import C30RSeatSpin.DiracPhysicalGerm
import integration_tod3.SpinActualDistinguishedCylinderLogSlabsHaveTrueUniformVolume

/-! Physical volume, in the original unscaled ADM chart and on the same
horizontal section. The original mass supplies the cubed density. Its
registered log shells then have bounded (not merely coordinate) volume.
Nothing about the metric volume of any other end is assumed. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff Manifold Matrix ENNReal
noncomputable section

theorem measured_lapse_and_conformal_limit_give_the_true_cubic_volume_density
    {Z:Type*} {f:Filter Z} (pt:Z→SpaceModel) (h:SpatialCov2) (L:SpaceModel→ℝ) (μ:ℝ) (mp:0<μ)
    (cal:Tendsto (fun x=>L (pt x)/‖pt x‖) f (𝓝 μ⁻¹))
    (near:Tendsto (fun x i j=>nativeSpinConformalMetric h L (pt x) i j) f (𝓝 actualSpinIdentitySlots)) :
    Tendsto (fun x=>‖pt x‖^3*actualHorizontalChartDensity h (pt x)) f (𝓝 (μ^3)) := by
  have ratio:Tendsto (fun x=>‖pt x‖/L (pt x)) f (𝓝 μ):=by
    simpa only [inv_div,inv_inv] using cal.inv₀ (inv_ne_zero mp.ne')
  have nz:∀ᶠx in f,L (pt x)≠0:=(cal.eventually_ne (inv_ne_zero mp.ne')).mono
    (fun x hd no=>hd (by rw [no,zero_div]))
  have scaled:Tendsto (fun x=>‖pt x‖^2 • h (pt x)) f (𝓝 (μ^2 • (1:SpinRealMatrix))):=by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have slot:Tendsto (fun x=>L (pt x)^2*h (pt x) i j) f (𝓝 ((1:SpinRealMatrix) i j)):=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp near i) j)
    have limit:=(ratio.pow 2).mul slot
    apply limit.congr'
    filter_upwards [nz] with x hx
    change (‖pt x‖/L (pt x))^2*(L (pt x)^2*h (pt x) i j)=‖pt x‖^2*h (pt x) i j
    field_simp
  have C:Continuous (fun H:SpinRealMatrix=>H.det):=continuous_id.matrix_det
  have result:=Real.continuous_sqrt.continuousAt.tendsto.comp (C.continuousAt.tendsto.comp scaled)
  have endDensity:Real.sqrt ((μ^2 • (1:SpinRealMatrix)).det)=μ^3:=by
    rw [show (μ^2 • (1:SpinRealMatrix)).det=(μ^3)^2 by rw [Matrix.det_smul,Matrix.det_one,Fintype.card_fin]; ring,
      Real.sqrt_sq (by positivity)]
  rw [endDensity] at result
  apply result.congr
  intro x
  change Real.sqrt ((‖pt x‖^2 • h (pt x)).det)=_
  have eq:(‖pt x‖^2 • h (pt x)).det=(‖pt x‖^3)^2*(h (pt x)).det:=by rw [Matrix.det_smul,Fintype.card_fin];ring
  rw [eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤‖pt x‖^3)]
  rfl

variable {Y I:Type*} [TopologicalSpace Y] [ChartedSpace SpaceModel Y] [Fintype I]
  [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] [SecondCountableTopology Y] [T2Space Y] [LocallyCompactSpace Y]

theorem actual_registered_distinguished_depth_slabs_are_paid_by_their_own_native_density
    (A:ActualSpatialMetricAtlas Y) (D:ActualSpinEndHeightCover Y I) (p:Y) (i:I)
    (T:D.tail i⊆(A.chart p).source) (b R:ℝ)
    (chartRad:∀x∈D.tail i,b<D.depth i x→‖A.chart p x‖=Real.exp (D.depth i x))
    (outer:∀y:SpaceModel,R≤‖y‖→y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧
      D.depth i ((A.chart p).symm y)=Real.log ‖y‖) (a:ℝ) (ap:0≤a)
    (density:∀ᶠx in D.markedEndFilter i,‖A.chart p x‖^3*actualHorizontalChartDensity (A.metric p) (A.chart p x)≤a):
    ∃K:ℝ,0≤K ∧ ∀n:ℕ,A.volume {x:Y|x∈D.tail i ∧ D.depth i x∈Icc (n:ℝ) ((n:ℝ)+1)}≤ENNReal.ofReal K := by
  let _ : IsLocallyFiniteMeasure A.volume:=A.volume_locallyFinite
  obtain ⟨s,ds⟩:=(D.eventually_on_same_marked_end i _).1 density
  let c:=max R (Real.exp s)
  have re:R≤c:=le_max_left _ _
  have global (y:SpaceModel) (hy:c≤‖y‖) : ‖y‖^3*actualHorizontalChartDensity (A.metric p) y≤a:=by
    obtain ⟨yt,xt,depth⟩:=outer y (re.trans hy)
    have ym:Real.exp s≤‖y‖:=(le_max_right _ _).trans hy
    have sd:s≤Real.log ‖y‖:=by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos s) ym
    have q:=ds ((A.chart p).symm y) xt (depth.symm ▸ sd)
    rwa [(A.chart p).right_inv yt] at q
  obtain ⟨v,vn,vol⟩:=actual_same_outer_log_annulus_metric_volume_uniform A p c a ap
    (fun y hy=>(outer y (re.trans hy)).1) global
  let cut:=max (max b c) 2+2
  have bc:b<cut:=by have q:=((le_max_left b c).trans (le_max_left (max b c) 2));dsimp [cut];linarith
  have cc:c<cut:=by have q:=((le_max_right b c).trans (le_max_left (max b c) 2));dsimp [cut];linarith
  have ct:2≤cut+1:=by have q:=le_max_right (max b c) (2:ℝ);dsimp [cut];linarith
  let core:={x:Y|D.height x≤cut+1}
  have compact:IsCompact core:=by
    change IsCompact {x:Y|D.height x≤cut+1}
    rw [D.height_actual_sublevel (cut+1) ct]
    exact D.core (cut+1) ct
  let K:=A.volume core+ENNReal.ofReal v
  have fin:K≠(⊤:ℝ≥0∞):=ENNReal.add_ne_top.mpr ⟨compact.measure_lt_top.ne,ENNReal.ofReal_ne_top⟩
  refine ⟨K.toReal,ENNReal.toReal_nonneg,?_⟩
  intro n
  rw [ENNReal.ofReal_toReal fin]
  by_cases early:(n:ℝ)≤cut
  · apply (measure_mono (t:=core) ?_).trans le_self_add
    intro x hx
    change D.height x≤cut+1
    rw [D.height_on_end i hx.1]
    exact (actual_spin_depth_profile_price _ (D.depthNonnegative i x hx.1)).2.trans (hx.2.2.trans (by linarith only [early]))
  · have late:cut<(n:ℝ):=lt_of_not_ge early
    have rc:c≤Real.exp (n:ℝ):=by linarith only [cc,late,Real.add_one_le_exp (n:ℝ)]
    apply (measure_mono ?_).trans ((vol n rc).trans le_add_self)
    intro x hx
    refine ⟨A.chart p x,?_,(A.chart p).left_inv (T hx.1)⟩
    change Real.exp (n:ℝ)≤‖A.chart p x‖ ∧ ‖A.chart p x‖≤Real.exp ((n:ℝ)+1)
    rw [chartRad x hx.1 ((bc.trans late).trans_le hx.2.1)]
    exact ⟨Real.exp_le_exp.mpr hx.2.1,Real.exp_le_exp.mpr hx.2.2⟩

#print axioms actual_registered_distinguished_depth_slabs_are_paid_by_their_own_native_density
#print axioms measured_lapse_and_conformal_limit_give_the_true_cubic_volume_density
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin