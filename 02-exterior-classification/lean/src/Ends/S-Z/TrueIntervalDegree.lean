import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_PHYSICAL_ANGULAR_AREA_ON_EVERY_RADIUS_PRESERVES_ALL_SIGNED_COLLAR_TESTS_WITH_THE_TRUE_STATIONARY_GRAPH_MULTIPLICITY_EVEN_WHEN_ITS_HEIGHT_IS_UNBOUNDED_AND_ITS_ANGULAR_DERIVATIVE_HAS_CRITICAL_POINTS_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4 MeasureTheory
/-- A reference test in a truncated genuine collar never calls for a common
bound on the moving height near radius zero, nor any continuation of that
height through the compact core. Its own compact radial support provides
the two radii needed to use the exact angular-area identity. -/
theorem ClassificationInput.other_end_actual_the_signed_degree_of_the_original_angular_graph_on_a_true_truncated_end_preserves_each_compactly_supported_sheet_test_using_only_the_height_on_that_end
    (H:ClassificationInput (M:=M) (S:=S))
    {C:Type*}[MetricSpace C][MeasurableSpace C][BorelSpace C]
    [CompactSpace C][Nonempty C][SecondCountableTopology C]
    (A:ActualOriginalAngleMetricAtlas C)(P:ℝ→C≃ₜC)
    (pc:Continuous (fun z:ℝ×C=>P z.1 z.2))(idP:∀y,P 0 y=y)
    (law:∀s t y,P (s+t) y=P s (P t y))(iso:∀t,A.Isometry (P t)):
    ∃ν:Measure C,IsFiniteMeasure ν∧
      (∀p,ν.restrict (A.chart p).source=(A.localMeasure p).restrict (A.chart p).source)∧
      ∀(a b:ℝ),a<b→∀(h v:ℝ×C→ℝ),
      ContinuousOn h {z|z.1∈Ioo a b}→ContinuousOn v {z|z.1∈Ioo a b}→
      (∀r∈Ioo a b,∀y:C,HasDerivAt (fun t=>h (r,P t y)) (v (r,y)) 0)→
      ∀(K:Set (ℝ×C)),IsCompact K→K⊆{z|z.1∈Ioo a b}→
      ∀g:ℝ×C→ℝ,Continuous g→(∀x∉K,g x=0)→
        let w:=fun s:ℝ×C=>(1-v s)*g (s.1,P (-h s) s.2)
        Continuous w ∧ HasCompactSupport w ∧
        Integrable w ((volume:Measure ℝ).prod ν)∧
        (∀s,s.1∉Prod.fst '' K→w s=0)∧
        (∫s,w s ∂(volume:Measure ℝ).prod ν)=∫s,g s ∂(volume:Measure ℝ).prod ν:=by
  classical
  obtain ⟨ν,nf,aread,all⟩:=
    H.other_end_actual_the_signed_degree_one_test_of_the_genuine_graph_uses_one_original_angle_area_on_the_whole_open_collar_and_the_same_physical_orbit_projection
      (R:=ℝ) A P pc idP law iso
  let _ : IsFiniteMeasure ν:=nf
  refine ⟨ν,nf,aread,?_⟩
  intro a b ab h v hc vc along K kc ki g gc gz w
  let J:Set ℝ:=Prod.fst '' K
  let Z:Set ℝ:=insert ((a+b)/2) J
  have jc:IsCompact J:=kc.image continuous_fst
  have zc:IsCompact Z:=jc.insert _
  have zn:Z.Nonempty:=⟨_,mem_insert _ _⟩
  have zi:Z⊆Ioo a b:=by
    rintro _ (hm|hj)
    · subst_vars
      exact ⟨by linarith,by linarith⟩
    · obtain ⟨x,hx,rfl⟩:=hj
      exact ki hx
  obtain ⟨u,uz,umin⟩:=zc.exists_isMinOn zn (continuous_id.continuousOn)
  obtain ⟨s,sz,smax⟩:=zc.exists_isMaxOn zn (continuous_id.continuousOn)
  have us:u≤s:=umin sz
  let clamp:=fun r:ℝ=>max u (min r s)
  have cc:Continuous clamp:=continuous_const.max (continuous_id.min continuous_const)
  have safe(r:ℝ):clamp r∈Ioo a b:=by
    refine ⟨(zi uz).1.trans_le (le_max_left _ _),?_⟩
    exact (max_le us (min_le_right _ _)).trans_lt (zi sz).2
  have same(r:ℝ)(rr:r∈J):clamp r=r:=by
    have rz:r∈Z:=mem_insert_of_mem _ rr
    exact (show max u (min r s)=r by rw [min_eq_left (smax rz),max_eq_right (umin rz)])
  let c:=fun x:ℝ×C=>(clamp x.1,x.2)
  have cc':Continuous c:=(cc.comp continuous_fst).prodMk continuous_snd
  have into:MapsTo c univ {z:ℝ×C|z.1∈Ioo a b}:=fun z _=>safe z.1
  let h':=h∘c
  let v':=v∘c
  have hc':Continuous h':=continuousOn_univ.mp (hc.comp cc'.continuousOn into)
  have vc':Continuous v':=continuousOn_univ.mp (vc.comp cc'.continuousOn into)
  have d'(r:ℝ)(y:C):HasDerivAt (fun t=>h' (r,P t y)) (v' (r,y)) 0:=along _ (safe r) y
  have gs:HasCompactSupport g:=kc.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx=>by by_contra n;exact hx (gz x n)) kc.isClosed)
  let w':=fun x:ℝ×C=>(1-v' x)*g (x.1,P (-h' x) x.2)
  have glob:=(all (volume:Measure ℝ) h' v' hc' vc' d').1 g gc gs
  have miss(r:ℝ)(hr:r∉J)(y:C):g (r,y)=0:=
    gz _ (fun hy=>hr ⟨(r,y),hy,rfl⟩)
  have equal:w=w':=by
    funext x
    by_cases hj:x.1∈J
    · have ck:c x=x:=Prod.ext (same _ hj) rfl
      change (1-v x)*g (x.1,P (-h x) x.2)=(1-v (c x))*g (x.1,P (-h (c x)) x.2)
      rw [ck]
    · change _*g (x.1,P (-h x) x.2)=_*g (x.1,P (-h' x) x.2)
      rw [miss _ hj,miss _ hj,mul_zero,mul_zero]
  have wc':Continuous w':=(continuous_const.sub vc').mul
    (gc.comp (continuous_fst.prodMk (pc.comp (hc'.neg.prodMk continuous_snd))))
  have wc:Continuous w:=equal.symm ▸ wc'
  have cs:HasCompactSupport w:=equal.symm ▸ glob.1
  exact ⟨wc,cs,wc.integrable_of_hasCompactSupport cs,(fun x hx=>by
    change _*g (x.1,P (-h x) x.2)=0
    rw [miss _ hx,mul_zero]),equal.symm ▸ glob.2⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_signed_degree_of_the_original_angular_graph_on_a_true_truncated_end_preserves_each_compactly_supported_sheet_test_using_only_the_height_on_that_end
