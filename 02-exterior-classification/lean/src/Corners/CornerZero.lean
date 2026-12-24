import C30RSeat03CornerRead
import C30RSeat03CornerRoom

open Set Filter Function Matrix
open scoped BigOperators Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- No stationarity is imposed on the perturbed metric. On the zero member
only, the actual boost cancels and all four normal-flux components are
functions of the radius, so the missing three native derivatives really vanish. -/
theorem c30r_zero_scale_angular_and_time_derivatives_cancel_in_the_same_true_radial_margin
    (G : C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ y₁ y₂ L p a C : ℝ)
    (h : Matrix (Fin 2) (Fin 2) ℝ) (U : Set C30RCornerCoord) (oU : IsOpen U)
    (reg : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) U)
    (base : ![0,0,y₁,y₂]∈U) (trace : G ![0,0,y₁,y₂]=c30rRindlerCov C 1 1 h)
    (c : 0<C) (k : 0<κ) (hd : 0<h.det) (l : 0<L) (pa : 0<p) (ap : 0<a)
    (z : SpaceTimeModel) (rad : 0<z 1) (sp : 0<1-(κ*L*p*a)^2*(z 1)^(2*p)) :
    c30rCornerParamMean G κ y₁ y₂ L p (0,a,z) ≤ -(κ*L*p*(p+1))*(z 1)^(p-1)/Real.sqrt C*a := by
  let O := c30rCornerPhysicalRoom G κ y₁ y₂ L p U
  have oo := (c30r_same_smooth_regular_wedge_produces_its_own_open_graph_room G κ y₁ y₂ L p U oU reg).1
  have here := c30r_original_zero_section_trace_places_its_whole_spacelike_scaled_profile_in_this_room
    G κ y₁ y₂ L p a C h U base trace c k hd z rad sp
  let F := c30rCornerParamFlux G κ y₁ y₂ L p
  let Q := c30rCornerNativeMetric G κ y₁ y₂ 0
  have dif (i : Ix4) : DifferentiableAt ℝ (F i) (0,a,z) :=
    (((c30r_desingularized_real_graph_pressure_flux_and_curvature_are_smooth_at_zero_scale
      G κ y₁ y₂ L p U O oo reg (fun _ h=>h.1) (fun _ h=>h.2.1)
      (fun _ h=>h.2.2.1) (fun _ h=>h.2.2.2)).2.1 i).contDiffAt (oo.mem_nhds here)).differentiableAt (by simp)
  have zero (x : SpaceTimeModel) : c30rCornerParamMetric G κ y₁ y₂ (0,a,x)=c30rRindlerCov C κ (x 1) h :=
    c30r_zero_scale_of_true_regular_metric_is_the_Rindler_tensor G κ y₁ y₂ C h trace _
  have radialOnly (x y : SpaceTimeModel) (eq:x 1=y 1) (i : Ix4) : F i (0,a,x)=F i (0,a,y) := by
    simp only [F,c30rCornerParamFlux,c30rCornerParamPressure,zero,c30rCornerParamSlope,eq]
  let line := fun (i:Ix4) (t:ℝ)=>normChartLine z (eAxis i) (t-z 1)
  have atZ (i:Ix4) : line i (z 1)=z := by simp [line,normChartLine]
  have lineD (i : Ix4) : HasDerivAt (line i) (eAxis i) (z 1) := by
    let s := fun t:ℝ=>t-z 1
    have v : HasDerivAt (normChartLine z (eAxis i)) (eAxis i) (s (z 1)) := by
      simpa [s] using normChartLine_jet z (eAxis i)
    have t : HasDerivAt s 1 (z 1) := (hasDerivAt_id' (z 1)).sub_const (z 1)
    change HasDerivAt ((normChartLine z (eAxis i)) ∘ s) (eAxis i) (z 1)
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using v.hasFDerivAt.comp_hasDerivAt (z 1) t
  have fline (i : Ix4) :
      HasDerivAt (fun t:ℝ=>F i (0,a,line i t)) ((fderiv ℝ (F i) (0,a,z)) (0,0,eAxis i)) (z 1) := by
    have H := (hasDerivAt_const (z 1) (0:ℝ)).prodMk ((hasDerivAt_const (z 1) a).prodMk (lineD i))
    exact (dif i).hasFDerivAt.comp_hasDerivAt_of_eq (z 1) H (by rw [atZ])
  have radius (i : Ix4) (t:ℝ) : (line i t) 1 = if i=1 then t else z 1 := by
    change z 1+(t-z 1)*(eAxis i 1)=_
    by_cases eq:i=1
    · simp [eAxis,eq] <;> ring
    · simp [eAxis,eq,Ne.symm eq]
  have kill (i:Ix4) (ne:i≠1) : (fderiv ℝ (F i) (0,a,z)) (0,0,eAxis i)=0 := by
    have v : (fun t:ℝ=>F i (0,a,line i t))=(fun _=>F i (0,a,z)) := by
      funext t; exact radialOnly _ _ (by rw [radius,if_neg ne]) i
    have f := fline i; rw [v] at f; exact f.unique (hasDerivAt_const _ _)
  have M (t:ℝ) : Q (line 1 t)=c30rRindlerCov C κ t h := by
    change c30rCornerParamMetric G κ y₁ y₂ (0,a,line 1 t)=_
    rw [zero,radius,if_pos rfl]
  let b := c30rRindlerBarrier 0 (L*a) 1 p
  let J := fun t:ℝ=>stationaryGraphSpatialFlux Q (c30rRindlerRadialSlope (deriv b t)) (line 1 t) 0
  have EJ : J=ᶠ[𝓝 (z 1)] (fun t:ℝ=>F 1 (0,a,line 1 t)) := by
    filter_upwards [Ioi_mem_nhds rad] with t t0
    have T : 0<t := t0
    have D : (Q (line 1 t)).det<0 := by
      rw [M,c30r_Rindler_determinant_read_of_original_normal_and_screen]; exact neg_neg_of_pos (by positivity)
    have fx := c30r_same_raw_scaled_metric_reads_its_own_native_densitized_normal G κ y₁ y₂ L p
      0 a (line 1 t) D 1
    change J t=_
    rw [show F 1 (0,a,line 1 t)=_ from fx]
    have slope : deriv b t=c30rCornerParamSlope L p (0,a,line 1 t) := by
      rw [show deriv b t= -(L*a*p)*t^(p-1) from c30r_Rindler_barrier_derivative 0 (L*a) 1 p t T]
      unfold c30rCornerParamSlope; rw [radius,if_pos rfl]; ring
    unfold J stationaryGraphSpatialFlux stationaryGraphNormalCoord stationaryGraphPressure
    rw [slope]
    rfl
  have mar := c30r_Rindler_true_radial_model_has_the_original_strict_pressure_margin Q (line 1) C κ
    (z 1) 0 (L*a) 1 p h c k rad hd (mul_pos l ap) pa (Filter.Eventually.of_forall M)
      (by rwa [show κ*(L*a)*p=κ*L*p*a by ring])
  change deriv J (z 1) / chartVolumeDensity Q (line 1 (z 1)) ≤ _ at mar
  rw [EJ.deriv_eq,(fline 1).deriv,atZ] at mar
  have vol : chartVolumeDensity Q z=Real.sqrt (-(c30rCornerParamMetric G κ y₁ y₂ (0,a,z)).det) := by
    change Real.sqrt |(c30rCornerParamMetric G κ y₁ y₂ (0,a,z)).det|=_
    rw [abs_of_neg here.2.2.1]
  rw [vol] at mar
  unfold c30rCornerParamMean
  change (∑ i:Ix4,(fderiv ℝ (F i) (0,a,z)) (0,0,eAxis i)) / _ ≤ _
  rw [Fin.sum_univ_four,kill 0 (by decide),kill 2 (by decide),kill 3 (by decide)]
  simp only [zero_add,add_zero]
  exact mar.trans_eq (by ring)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_zero_scale_angular_and_time_derivatives_cancel_in_the_same_true_radial_margin
