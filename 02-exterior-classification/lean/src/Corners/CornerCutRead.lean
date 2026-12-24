import C30RSeat03CornerCutTensor
open Set Filter Function Matrix
open scoped BigOperators Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

theorem c30r_fixed_cut_family_reads_native_pressure (A : C30RCornerMetricFamily)
    (L p e a:ℝ) (x:SpaceTimeModel) : c30rCornerCutPressure A L p (e,a,x)=
      stationaryGraphPressure (fun z=>A (e,a,z)) (c30rCornerNativeSlope L p a) x := by
  unfold c30rCornerCutPressure stationaryGraphPressure c30rCornerNativeSlope
  simp [c30rRindlerRadialSlope,c30rCornerParamSlope] <;> ring

theorem c30r_fixed_cut_family_reads_native_density (A : C30RCornerMetricFamily)
    (L p e a:ℝ) (x:SpaceTimeModel) (d : (A (e,a,x)).det<0) (i:Ix4) :
    c30rCornerCutFlux A L p i (e,a,x)=chartVolumeDensity (fun z=>A (e,a,z)) x*
      stationaryGraphNormalCoord (fun z=>A (e,a,z)) (c30rCornerNativeSlope L p a) x i := by
  unfold c30rCornerCutFlux
  rw [c30r_fixed_cut_family_reads_native_pressure]
  change Real.sqrt (-_)*(_-_)/_ = Real.sqrt |(A (e,a,x)).det| * (_/_)
  rw [abs_of_neg d]
  unfold c30rCornerNativeSlope
  simp [c30rRindlerRadialSlope,c30rCornerParamSlope] <;> ring
/-- On a valid local chart room the P, flux and signed curvature vary
with the physical scale; in native coordinates the last field is literally
the metric divergence of the true unit normal, including the time slot. -/
theorem c30r_actual_ratio_cut_tensor_mean_is_the_physical_four_divergence
    (A : C30RCornerMetricFamily) (L p e a:ℝ) (x:SpaceTimeModel)
    (V : Set C30RCornerParameter) (vo : IsOpen V) (sm : ∀ i j,ContDiffOn ℝ ∞ (fun w=>A w i j) V)
    (inO : (e,a,x)∈c30rCornerCutRoom A L p V) (sym : (A (e,a,x)).transpose=A (e,a,x)) :
    c30rCornerCutMean A L p (e,a,x)=chartVectorDivergence (fun z=>A (e,a,z))
      (stationaryGraphNormalCoord (fun z=>A (e,a,z)) (c30rCornerNativeSlope L p a)) x := by
  let O := c30rCornerCutRoom A L p V
  obtain ⟨oo,F,_⟩ := c30r_real_angular_cut_tensor_prices_its_own_inv_flux_and_four_dimensional_first_jet A L p V vo sm
  have r (w) (h:w∈O) : 0<w.2.2 1 := h.2.1
  have d (w) (h:w∈O) : (A w).det<0 := h.2.2.1
  have s (w) (h:w∈O) : 0<c30rCornerCutPressure A L p w := h.2.2.2
  let M : Cov2 := fun z=>A (e,a,z)
  let b := c30rCornerNativeSlope L p a
  let N := stationaryGraphNormalCoord M b
  let w : C30RCornerParameter := (e,a,x)
  let emb := fun y:SpaceTimeModel => ((e,a,y):C30RCornerParameter)
  have embS : ContDiff ℝ ∞ emb := contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have mS (i j : Ix4) : ContDiffOn ℝ ∞ (fun w=>A w i j) O := (sm i j).mono (fun _ h=>h.1)
  have qS (i j : Ix4) := actualMatrix_inverse_coefficient_contDiffOn O A mS (fun u H=>(d u H).ne) i j
  have gate : ∀ᶠ y in 𝓝 x,emb y∈O := embS.continuous.continuousAt.eventually (oo.mem_nhds inO)
  have metric : MetricJetAt M x := by
    intro i j
    change DifferentiableAt ℝ ((fun w:C30RCornerParameter=>A w i j) ∘ emb) x
    have D : DifferentiableAt ℝ (fun w:C30RCornerParameter=>A w i j) (emb x) :=
      ((mS i j).contDiffAt (oo.mem_nhds inO)).differentiableAt (by simp)
    exact D.comp x (embS.differentiable (by simp) x)
  have inv : MetricJetAt (fun q=>(M q)⁻¹) x := by
    intro i j
    change DifferentiableAt ℝ ((fun w:C30RCornerParameter=>(A w)⁻¹ i j) ∘ emb) x
    have D : DifferentiableAt ℝ (fun w:C30RCornerParameter=>(A w)⁻¹ i j) (emb x) :=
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
    rw [←c30r_fixed_cut_family_reads_native_pressure]; exact s w inO
  have NN := stationaryGraphNormalCoord_differentiable M b x inv bs P
  have weight := chartVolume_weighted_actual M N x metric sym (d w inO) NN
  have vol : chartVolumeDensity M x=Real.sqrt (-(A w).det) := by
    change Real.sqrt |(A w).det|=_
    rw [abs_of_neg (d w inO)]
  have v0 : Real.sqrt (-(A w).det)≠0 :=
    (Real.sqrt_pos.mpr (neg_pos.mpr (d w inO))).ne'
  change _ / Real.sqrt (-(A w).det) = chartVectorDivergence M N x
  apply (div_eq_iff v0).mpr
  rw [←vol,mul_comm,←weight]
  apply Finset.sum_congr rfl; intro i _
  have f := ((F i).contDiffAt (oo.mem_nhds inO)).differentiableAt (by simp)
  rw [←c30r_corner_first_jet_variation_is_along_the_real_physical_axis f i]
  have eq : (fun y:SpaceTimeModel=>c30rCornerCutFlux A L p i (e,a,y))=ᶠ[𝓝 x]
      (fun y=>chartVolumeDensity M y*N y i) := by
    filter_upwards [gate] with y H
    exact c30r_fixed_cut_family_reads_native_density A L p e a y (d _ H) i
  change fderiv ℝ _ x (eAxis i)=fderiv ℝ _ x (eAxis i)
  rw [eq.fderiv_eq]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_actual_ratio_cut_tensor_mean_is_the_physical_four_divergence
