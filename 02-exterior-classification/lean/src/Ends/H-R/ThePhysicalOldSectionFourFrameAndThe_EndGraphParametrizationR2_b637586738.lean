import TOD6_OTHER_END_ACTUAL_C30R_THE_FUTURE_OBSERVER_AND_THE_ACTUAL_ORIENTED_SPACETIME_INDUCE_ONE_LOCALLY_CONSTANT_ORIENTATION_ON_ALL_REAL_SPATIAL_SECTION_CHARTS_EVEN_WHEN_THE_STATIONARY_FIELD_IS_TANGENT
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.SpinClifford EMClassification.Tod4
noncomputable section
set_option autoImplicit false
variable {M S Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace Y]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Change the three spatial legs of an actual four-frame, without changing
the observer; the spatial map may be singular. -/
private theorem sameObserver_realParametrization_change
    (W:SpaceTimeModel)(L:SpaceModel→L[ℝ]SpaceTimeModel)(J:SpaceModel→L[ℝ]SpaceModel):
    (restMassActualSectionFrame W (L.comp J)).det=
      (restMassActualSectionFrame W L).det*(actualSpatialTransferMatrix J).det:=by
  let A:=actualSpatialTransferMatrix J
  have hJ(i:Ix3):J (endUnitAxis i)=∑ b:Ix3,A b i • endUnitAxis b:=by
    change J (endUnitAxis i)=∑ b:Ix3,actualSpatialTransferMatrix J b i • endUnitAxis b
    simp only [actual_spatial_transfer_axis]
    exact (sum_smul_endUnitAxis _).symm
  have hm:(1:Matrix Ix4 Ix4 ℝ)*restMassActualSectionFrame W (L.comp J)=
      restMassActualSectionFrame W L*restMassActualSpatialBlockExtended A:=by
    apply rest_mass_actual_section_frame_transition
    · intro a
      simp [Matrix.one_apply,ite_mul]
    · intro a i
      simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      change L (J (endUnitAxis i)) a=∑ b:Ix3,L (endUnitAxis b) a*A b i
      rw [hJ]
      let R:=(axisRead a).comp L
      change R (∑ b:Ix3,A b i • endUnitAxis b)=∑ b:Ix3,R (endUnitAxis b)*A b i
      rw [map_sum]
      exact Finset.sum_congr rfl (fun b _=>by rw [map_smul,smul_eq_mul,mul_comm])
  rw [one_mul] at hm
  rw [hm,Matrix.det_mul,rest_mass_actual_spatial_block_extended_det]

/-- Compare the *same* signed-degree atlas on the original cooriented
section to an arbitrary written true end graph through its material point.
The nonzero factor is precisely the absolute value of the original
observer four-frame. Thus a positive end chart has the required true
spacetime sign, including when the orbit projection of this chart is
critical. Neither the sign nor the rank of the orbit projection appears. -/
theorem the_actual_cooriented_old_section_chart_of_the_original_signed_degree_gives_the_true_spacetime_four_frame_of_any_parameterization_at_its_own_physical_point
    {H:ClassificationInput (M:=M) (S:=S)}(o:ActualOrientationOn H.outside)
    (B B':ActualSpatialMetricAtlas Y)(ι:Y→M)(P:RestActualSpatialSectionCoordinates B ι H.outside)
    (ε:Y→ℝ)(sq:∀p,ε p*ε p=1)(flip:∀p z,B'.chart p z=ε p • B.chart p z)
    (coor:∀p, ε p=P.futurePhysicalSign o p (B.chart p p))
    (rank:∀p y,y∈(B.chart p).target→(P.futureFrameAt p y).det≠0)
    (χ:SpaceModel→Y)(x:SpaceModel)(hc:ContinuousAt χ x)
    (hd:DifferentiableAt ℝ ((B.chart (χ x))∘χ) x):
    let p:=χ x;let e:=extChartAt STModel (P.anchor p);let y:=B.chart p p
    let W:=writtenTime H.timeDirection (P.anchor p) (e (ι p))
    let F:=restMassActualSectionFrame W (fderiv ℝ (e ∘ ι ∘ χ) x)
    let cp:=actualSpatialJacobian ((B'.chart p)∘χ) x
    (o.sign (P.anchor p) (e (ι p))*F.det=|(P.futureFrameAt p y).det| * cp.det) ∧
       (0<o.sign (P.anchor p) (e (ι p))*F.det ↔ 0<cp.det):=by
  let p:=χ x
  let e:=extChartAt STModel (P.anchor p)
  let c:=B.chart p
  let η:SpaceModel→SpaceModel:=c∘χ
  let y:=c p
  let L:=fderiv ℝ (P.read p) y
  let J:=fderiv ℝ η x
  let W:=writtenTime H.timeDirection (P.anchor p) (e (ι p))
  let F:=restMassActualSectionFrame W (fderiv ℝ (e ∘ ι ∘ χ) x)
  let F₀:=P.futureFrameAt p y
  let cp:=actualSpatialJacobian ((B'.chart p)∘χ) x
  let σ:=o.sign (P.anchor p) (e (ι p))
  change (σ*F.det=|F₀.det| * cp.det) ∧ (0<σ*F.det ↔ 0<cp.det)
  have hx:p∈c.source:=B.memSource p
  have hy:y∈c.target:=c.map_source hx
  have read:P.read p y=e (ι p):=P.read_on_source hx
  have sm:DifferentiableAt ℝ (P.read p) y:=
    (((P.smooth p) y hy).contDiffAt (c.open_target.mem_nhds hy)).differentiableAt (by simp)
  have germ:e ∘ ι ∘ χ=ᶠ[𝓝 x] (P.read p) ∘ η:=by
    filter_upwards [hc.tendsto.eventually (c.open_source.mem_nhds hx)] with z hz
    exact (P.read_on_source hz).symm
  have chain:fderiv ℝ (e ∘ ι ∘ χ) x=L.comp J:=germ.fderiv_eq.trans (fderiv_comp x sm hd)
  have phys:F₀=restMassActualSectionFrame W L:=by
    change restMassActualSectionFrame (writtenTime H.timeDirection (P.anchor p) (P.read p y)) L=_
    rw [read]
  have actual:F.det=F₀.det*(actualSpatialTransferMatrix J).det:=by
    change (restMassActualSectionFrame W (fderiv ℝ (e ∘ ι ∘ χ) x)).det=_
    rw [chain,phys]
    exact sameObserver_realParametrization_change W L J
  have nz:F₀.det≠0:=rank p y hy
  have neg:ε p=σ*(F₀.det/|F₀.det|):=by
    rw [coor]
    change o.sign (P.anchor p) (P.read p y)*(F₀.det/|F₀.det|)=_
    rw [read]
  have σdet:σ*F₀.det=|F₀.det| * (ε p):=by
    rw [neg]
    field_simp [abs_ne_zero.mpr nz]
  let mult:SpaceModel→L[ℝ]SpaceModel:=ε p • ContinuousLinearMap.id ℝ SpaceModel
  have ch:((B'.chart p)∘χ)=mult∘η:=by funext z;exact flip p (χ z)
  have jet:fderiv ℝ ((B'.chart p)∘χ) x=mult.comp J:=by
    rw [ch];exact (mult.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have mat:cp=ε p • actualSpatialTransferMatrix J:=by
    ext i k
    change actualSpatialTransferMatrix (fderiv ℝ ((B'.chart p)∘χ) x) i k=_
    rw [jet,actual_spatial_transfer_axis,Matrix.smul_apply,actual_spatial_transfer_axis]
    rfl
  have det:cp.det=ε p*(actualSpatialTransferMatrix J).det:=by
    rw [mat,Matrix.det_smul,Fintype.card_fin,show ε p^3=ε p from by
      calc
        _=(ε p*ε p)*ε p:=by ring
        _=ε p:=by rw [sq,one_mul]]
  have compare:σ*F.det=|F₀.det| * cp.det:=by
    rw [actual,←mul_assoc,σdet,det,mul_assoc]
  exact ⟨compare,by rw [compare];exact mul_pos_iff_of_pos_left (abs_pos.mpr nz)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_cooriented_old_section_chart_of_the_original_signed_degree_gives_the_true_spacetime_four_frame_of_any_parameterization_at_its_own_physical_point
