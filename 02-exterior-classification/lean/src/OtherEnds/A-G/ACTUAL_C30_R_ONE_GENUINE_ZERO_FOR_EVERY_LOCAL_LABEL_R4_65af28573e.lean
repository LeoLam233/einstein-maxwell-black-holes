import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_RADIAL_EXP_WRITTEN_ARC_R5
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_MOVING_EXPONENTIAL_HAS_THE_TRUE_WRITTEN_GERM_ZERO_LAUNCH_JET_AND_TWO_DERIVATIVES_AT_EACH_ADMITTED_PHASE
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

theorem ClassificationInput.every_actual_zero_section_of_its_original_transverse_exponential_pays_one_uniform_signed_affine_strip_with_the_same_radial_curves_at_all_nearby_labels
    (H:ClassificationInput (M:=M) (S:=S)) {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b:E→M)(N:(x:E)→TVec (b x))(O:Set E)(Oo:IsOpen O)(x:E)(hx:x∈O)(c:M)
    (hsrc:∀y∈O,b y∈(extChartAt STModel c).source)(bc:ContinuousOn b O)
    (bs:∀y∈O,ContDiffAt ℝ (1+1) (fun k:E=>extChartAt STModel c (b k)) y)
    (ns:∀y∈O,ContDiffAt ℝ (1+1) (fun k:E=>chartForward c (b k) (N k)) y):
    let e:=extChartAt STModel c;let S:=fun z:ℝ×E=>H.actualExpBase (b z.2,z.1 • N z.2)
    ∃d:ℝ,0<d ∧ ∃V:Set E,IsOpen V ∧ x∈V ∧ V⊆O ∧
      (∀z∈Icc (-d) d ×ˢ V,S z∈e.source ∧ ContDiffAt ℝ (1+1) (e ∘ S) z) ∧
      ∀y∈V,∃q:ℝ→GeodesicState,TrueGeodesicArc (coordTensor H.g c) e.target q (Icc (-d) d) ∧
        (∀r∈Icc (-d) d,e (S (r,y))=(q r).1) ∧ q 0=phaseIn c (b y,N y):=by
  intro e S
  let C:=fun y:E=>e (b y)
  let L:=fun y:E=>chartForward c (b y) (N y)
  let P:=fun z:ℝ×E=>(C z.2,z.1 • L z.2)
  obtain ⟨A⟩:=actualChartIVP_exists H.g H.g_smooth H.lorentz c e.target (isOpen_extChartAt_target c)
    (Subset.refl _) (C x) (e.map_source (hsrc x hx))
  have at0:P (0,x)∈A.domain:=by simpa only [P,zero_smul] using A.domain_mem
  have smooth(z:ℝ×E)(hz:z.2∈O):ContDiffAt ℝ (1+1) P z:=
    ((bs _ hz).comp z contDiffAt_snd).prodMk (contDiffAt_fst.smul ((ns _ hz).comp z contDiffAt_snd))
  have nb:{z:ℝ×E | P z∈A.domain}∈𝓝 (0,x):=(smooth (0,x) hx).continuousAt.preimage_mem_nhds (A.domain_open.mem_nhds at0)
  obtain ⟨J,hJ,B,hB,sub⟩:=mem_nhds_prod_iff.mp nb
  obtain ⟨d,dp,ball⟩:=Metric.nhds_basis_closedBall.mem_iff.mp hJ
  obtain ⟨V,Vs,Vo,xV⟩:=_root_.mem_nhds_iff.mp (inter_mem hB (Oo.mem_nhds hx))
  have vo:V⊆O:=fun _ hy=>(Vs hy).2
  have adm {r:ℝ}{y:E}(hr:r∈Icc (-d) d)(hy:y∈V):P (r,y)∈A.domain:=by
    apply sub
    refine ⟨ball ?_,(Vs hy).1⟩
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le];exact hr
  have ident(r:ℝ)(y:E):phaseIn c (b y,r • N y)=P (r,y):=by
    apply Prod.ext;rfl;exact (chartForward c (b y)).map_smul r (N y)
  refine ⟨d,dp,V,Vo,xV,vo,?_,?_⟩
  · intro z hz
    have yO:=vo hz.2
    have hc:=hsrc _ yO
    have a:phaseIn c (b z.2,z.1 • N z.2)∈A.domain:=(ident ..) ▸ (adm hz.1 hz.2)
    obtain ⟨sr,_⟩:=H.horizon_actual_exp_of_physical_launch_same_chart c A (Subset.refl _) hc a
    refine ⟨sr,?_⟩
    apply H.other_end_actual_original_moving_physical_exp_is_twice_smooth_at_every_admitted_phase
      (fun z:ℝ×E=>b z.2) (fun z=>z.1 • N z.2) z c hc ((bc.continuousAt (Oo.mem_nhds yO)).comp continuousAt_snd)
      ((bs _ yO).comp z contDiffAt_snd) _ A a
    exact (contDiffAt_fst.smul ((ns _ yO).comp z contDiffAt_snd)).congr_of_eventuallyEq
      (Eventually.of_forall (fun w:ℝ×E=>(chartForward c (b w.2)).map_smul w.1 (N w.2)))
  · intro y hy
    let u:=P (d,y)
    have ud:u∈A.domain:=adm ⟨by linarith,le_rfl⟩ hy
    have mulbound(t:ℝ)(ht:t∈Icc (-1:ℝ) 1):t*d∈Icc (-d) d:=by
      constructor
      · simpa using mul_le_mul_of_nonneg_right ht.1 dp.le
      · simpa using mul_le_mul_of_nonneg_right ht.2 dp.le
    have scaled(t:ℝ):geodesicStateScale t u=P (t*d,y):=by
      apply Prod.ext;rfl;simp only [u,P,geodesicStateScale_apply,smul_smul]
    have sprays:=actualWritten_regularSpray H.g H.g_smooth H.lorentz c (Subset.refl e.target)
    obtain ⟨line,geod⟩:=H.actual_canonical_radial_exp_written_arc c A (Subset.refl _) sprays ud
      (Icc (-1:ℝ) 1) (Subset.refl _) (fun t ht=>scaled t ▸ adm (mulbound t ht) hy)
    have times:MapsTo (fun r:ℝ=>d⁻¹*r) (Icc (-d) d) (Icc (-1:ℝ) 1):=by
      intro r hr
      have eq:d⁻¹*r=r/d:=by ring
      change d⁻¹*r∈Icc (-1:ℝ) 1
      rw [eq];constructor
      · exact (le_div_iff₀ dp).2 (by simpa using hr.1)
      · exact (div_le_iff₀ dp).2 (by simpa using hr.2)
    refine ⟨_,trueGeodesicArc_scale _ _ _ _ _ d⁻¹ geod times,?_,?_⟩
    · intro r hr
      have h:=line (d⁻¹*r) (times hr)
      have eq:(d⁻¹*r)*d=r:=by field_simp
      have walk:phaseOut c (geodesicStateScale (d⁻¹*r) u)=(b y,r • N y):=by
        rw [scaled,eq,←ident];exact phaseOut_in c (z:=(b y,r • N y)) (hsrc y (vo hy))
      have read:=h.2
      change e (H.actualExpBase (phaseOut c (geodesicStateScale (d⁻¹*r) u)))=(A.unitArc u (d⁻¹*r)).1 at read
      rw [walk] at read;exact read
    · simp only [mul_zero,A.unitArc_zero,geodesicStateScale_apply,u,P,smul_smul,inv_mul_cancel₀ dp.ne',one_smul]
      rfl
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_actual_zero_section_of_its_original_transverse_exponential_pays_one_uniform_signed_affine_strip_with_the_same_radial_curves_at_all_nearby_labels
