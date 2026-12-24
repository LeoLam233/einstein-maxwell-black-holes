import C30RSeat03CornerJet

open Set Filter Function Matrix
open scoped BigOperators Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
def c30rCornerNativeMetric (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ e : ℝ) : Cov2 :=
  fun x=>c30rCornerParamMetric G κ y₁ y₂ (e,0,x)
def c30rCornerNativeSlope (L p a : ℝ) : GraphSlopeField :=
  fun x=>c30rRindlerRadialSlope (c30rCornerParamSlope L p (0,a,x)) x

theorem c30r_same_raw_scaled_metric_reads_its_own_native_pressure
    (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ L p e a : ℝ) (x : SpaceTimeModel) :
    c30rCornerParamPressure G κ y₁ y₂ L p (e,a,x)=
    stationaryGraphPressure (c30rCornerNativeMetric G κ y₁ y₂ e) (c30rCornerNativeSlope L p a) x := by
  unfold stationaryGraphPressure c30rCornerParamPressure c30rCornerNativeMetric c30rCornerNativeSlope
  simp [c30rRindlerRadialSlope,c30rCornerParamMetric,c30rCornerParamSlope] <;> ring

theorem c30r_same_raw_scaled_metric_reads_its_own_native_densitized_normal
    (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ L p e a : ℝ) (x : SpaceTimeModel)
    (det : (c30rCornerParamMetric G κ y₁ y₂ (e,a,x)).det<0) (i : Ix4) :
    c30rCornerParamFlux G κ y₁ y₂ L p i (e,a,x)=
      chartVolumeDensity (c30rCornerNativeMetric G κ y₁ y₂ e) x *
      stationaryGraphNormalCoord (c30rCornerNativeMetric G κ y₁ y₂ e) (c30rCornerNativeSlope L p a) x i := by
  unfold c30rCornerParamFlux
  rw [c30r_same_raw_scaled_metric_reads_its_own_native_pressure]
  change Real.sqrt (-_)*(_-_)/_ = Real.sqrt |(c30rCornerParamMetric G κ y₁ y₂ (e,a,x)).det| * (_/_)
  rw [abs_of_neg det]
  unfold c30rCornerNativeSlope c30rCornerNativeMetric
  simp [c30rRindlerRadialSlope,c30rCornerParamMetric,c30rCornerParamSlope] <;> ring

theorem c30r_corner_first_jet_variation_is_along_the_real_physical_axis
    {f : C30RCornerParameter→ℝ} {e a : ℝ} {x : SpaceTimeModel}
    (diff : DifferentiableAt ℝ f (e,a,x)) (i : Ix4) :
    chartPartial (fun y=>f (e,a,y)) x i=(fderiv ℝ f (e,a,x)) (0,0,eAxis i) := by
  let g := fun y:SpaceTimeModel=>(e,a,y)
  let L : SpaceTimeModel→L[ℝ]C30RCornerParameter :=
    (0:SpaceTimeModel→L[ℝ]ℝ).prod ((0:SpaceTimeModel→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ _))
  have h : HasFDerivAt g L x :=
    (hasFDerivAt_const e x).prodMk ((hasFDerivAt_const a x).prodMk (hasFDerivAt_id x))
  have D := diff.hasFDerivAt.comp x h
  change (fderiv ℝ (f∘g) x) (eAxis i)=_
  rw [D.fderiv]
  rfl

/-- On a valid local chart room the P, flux and signed curvature vary
with the physical scale; in native coordinates the last field is literally
the metric divergence of the true unit normal, including the time slot. -/
theorem c30r_corner_price_is_the_native_four_divergence_of_its_same_graph_normal
    (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ L p e a : ℝ) (x : SpaceTimeModel)
    (U : Set C30RCornerCoord) (O : Set C30RCornerParameter) (oo : IsOpen O)
    (reg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U)
    (where_ : MapsTo (c30rCornerRegEvent κ y₁ y₂) O U)
    (r : ∀ w∈O, 0<w.2.2 1)
    (d : ∀ w∈O, (c30rCornerParamMetric G κ y₁ y₂ w).det<0)
    (s : ∀ w∈O, 0<c30rCornerParamPressure G κ y₁ y₂ L p w)
    (inO : (e,a,x)∈O)
    (sym : (c30rCornerNativeMetric G κ y₁ y₂ e x).transpose=c30rCornerNativeMetric G κ y₁ y₂ e x) :
    c30rCornerParamMean G κ y₁ y₂ L p (e,a,x)=
    chartVectorDivergence (c30rCornerNativeMetric G κ y₁ y₂ e)
      (stationaryGraphNormalCoord (c30rCornerNativeMetric G κ y₁ y₂ e) (c30rCornerNativeSlope L p a)) x := by
  let M := c30rCornerNativeMetric G κ y₁ y₂ e
  let b := c30rCornerNativeSlope L p a
  let N := stationaryGraphNormalCoord M b
  let w : C30RCornerParameter := (e,a,x)
  let emb := fun y:SpaceTimeModel => ((e,a,y):C30RCornerParameter)
  have embS : ContDiff ℝ ∞ emb := contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  obtain ⟨_,F,_⟩ := c30r_desingularized_real_graph_pressure_flux_and_curvature_are_smooth_at_zero_scale
    G κ y₁ y₂ L p U O oo reg where_ r d s
  have mS := c30r_desingularized_real_metric_is_jointly_smooth_through_scale_zero G κ y₁ y₂ U O reg where_
  have qS (i j : Ix4) := actualMatrix_inverse_coefficient_contDiffOn O (c30rCornerParamMetric G κ y₁ y₂)
    mS (fun u H=>(d u H).ne) i j
  have gate : ∀ᶠ y in 𝓝 x,emb y∈O := embS.continuous.continuousAt.eventually (oo.mem_nhds inO)
  have metric : MetricJetAt M x := by
    intro i j
    change DifferentiableAt ℝ ((fun w:C30RCornerParameter=>c30rCornerParamMetric G κ y₁ y₂ w i j) ∘ emb) x
    have D : DifferentiableAt ℝ (fun w:C30RCornerParameter=>c30rCornerParamMetric G κ y₁ y₂ w i j) (emb x) :=
      ((mS i j).contDiffAt (oo.mem_nhds inO)).differentiableAt (by simp)
    exact D.comp x (embS.differentiable (by simp) x)
  have inv : MetricJetAt (fun q=>(M q)⁻¹) x := by
    intro i j
    change DifferentiableAt ℝ ((fun w:C30RCornerParameter=>(c30rCornerParamMetric G κ y₁ y₂ w)⁻¹ i j) ∘ emb) x
    have D : DifferentiableAt ℝ (fun w:C30RCornerParameter=>(c30rCornerParamMetric G κ y₁ y₂ w)⁻¹ i j) (emb x) :=
      ((qS i j).contDiffAt (oo.mem_nhds inO)).differentiableAt (by simp)
    exact D.comp x (embS.differentiable (by simp) x)
  have rd : DifferentiableAt ℝ (fun v:SpaceTimeModel=>v 1) x :=
    (show SpaceTimeModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix4=>ℝ) 1).differentiableAt
  have dp : DifferentiableAt ℝ (fun t:ℝ=>t^(p-1)) (x 1) :=
    (Real.hasDerivAt_rpow_const (p:=p-1) (x:=x 1) (Or.inl (r w inO).ne')).differentiableAt
  have bp : DifferentiableAt ℝ (fun y:SpaceTimeModel=>c30rCornerParamSlope L p (0,a,y)) x := by
    change DifferentiableAt ℝ (fun y:SpaceTimeModel=> (-(L*p)*a)*(y 1)^(p-1)) x
    have Pp : DifferentiableAt ℝ ((fun t:ℝ=>t^(p-1)) ∘ (fun v:SpaceTimeModel=>v 1)) x := dp.comp x rd
    apply (differentiableAt_const (𝕜:=ℝ) (x:=x) (c:= -(L*p)*a)).mul
    exact Pp
  have bs (i : Ix3) : DifferentiableAt ℝ (fun y=>b y i) x := by
    by_cases hi:i=0
    · simpa [b,c30rCornerNativeSlope,c30rRindlerRadialSlope,hi] using bp
    · simpa [b,c30rCornerNativeSlope,c30rRindlerRadialSlope,hi] using
        (differentiableAt_const (𝕜:=ℝ) (x:=x) (c:=(0:ℝ)))
  have P : 0<stationaryGraphPressure M b x := by
    rw [←c30r_same_raw_scaled_metric_reads_its_own_native_pressure]; exact s w inO
  have NN := stationaryGraphNormalCoord_differentiable M b x inv bs P
  have weight := chartVolume_weighted_actual M N x metric sym (d w inO) NN
  have vol : chartVolumeDensity M x=Real.sqrt (-(c30rCornerParamMetric G κ y₁ y₂ w).det) := by
    change Real.sqrt |(c30rCornerParamMetric G κ y₁ y₂ w).det|=_
    rw [abs_of_neg (d w inO)]
  have v0 : Real.sqrt (-(c30rCornerParamMetric G κ y₁ y₂ w).det)≠0 :=
    (Real.sqrt_pos.mpr (neg_pos.mpr (d w inO))).ne'
  change _ / Real.sqrt (-(c30rCornerParamMetric G κ y₁ y₂ w).det) = chartVectorDivergence M N x
  apply (div_eq_iff v0).mpr
  rw [←vol,mul_comm,←weight]
  apply Finset.sum_congr rfl; intro i _
  have f := ((F i).contDiffAt (oo.mem_nhds inO)).differentiableAt (by simp)
  rw [←c30r_corner_first_jet_variation_is_along_the_real_physical_axis f i]
  have eq : (fun y:SpaceTimeModel=>c30rCornerParamFlux G κ y₁ y₂ L p i (e,a,y))=ᶠ[𝓝 x]
      (fun y=>chartVolumeDensity M y*N y i) := by
    filter_upwards [gate] with y H
    exact c30r_same_raw_scaled_metric_reads_its_own_native_densitized_normal G κ y₁ y₂ L p e a y (d _ H) i
  change fderiv ℝ _ x (eAxis i)=fderiv ℝ _ x (eAxis i)
  rw [eq.fderiv_eq]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_corner_price_is_the_native_four_divergence_of_its_same_graph_normal
