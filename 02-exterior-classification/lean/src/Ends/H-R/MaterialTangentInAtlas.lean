import C30RSeatEndsTransportedMaterialImmersion
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
/-- The genuine native product chart, and its actual local inverse, transfer
both immersion and section-metric positivity without postulating that a
projection to orbit space has nonsingular derivative. -/
theorem the_real_angular_chart_transports_material_central_rank_and_original_positive_screen_to_and_from_its_written_coordinates
    {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
    {X:Type*}[TopologicalSpace X][ChartedSpace V X][IsManifold 𝓘(ℝ,V) ∞ X]
    {Y:Type*}[TopologicalSpace Y][ChartedSpace SpaceTimeModel Y][IsManifold STModel ∞ Y]
    (x:X)(q:X→Y)(J:ℝ×X→Y)(g:(m:Y)→TVec m→L[ℝ] TVec m→L[ℝ]ℝ)
    (qs:ContMDiff 𝓘(ℝ,V) STModel ∞ q)
    (pos:∀v:V,v≠0→let D:=mfderiv 𝓘(ℝ,V) STModel q x v;0<g (q x) D D):
    let e:=chartAt V x;let a:=e x;let p:ℝ×X:=(0,x)
    let i:=fun z:ℝ×V=>(z.1,e.symm z.2)
    let h:=q∘e.symm
    ContMDiffAt 𝓘(ℝ,V) STModel ∞ h a ∧
      (∀v:V,v≠0→let D:=mfderiv 𝓘(ℝ,V) STModel h a v;0<g (h a) D D) ∧
      (ContMDiffAt 𝓘(ℝ,ℝ×V) STModel ∞ (J∘i) (0,a) →
       Injective (mfderiv 𝓘(ℝ,ℝ×V) STModel (J∘i) (0,a)) →
       ContMDiffAt (RModel.prod 𝓘(ℝ,V)) STModel ∞ J p ∧
       Injective (mfderiv (RModel.prod 𝓘(ℝ,V)) STModel J p)):=by
  intro e a p i h
  let I:=𝓘(ℝ,V);let K:=RModel.prod I;let A:=𝓘(ℝ,ℝ×V)
  have own:x∈e.source:=mem_chart_source V x
  have hit:a∈e.target:=e.map_source own
  have ex:e.symm a=x:=e.left_inv own
  have f:ContMDiffAt I I ∞ e x:=(contMDiffOn_chart (I:=I) (x:=x)).contMDiffAt (e.open_source.mem_nhds own)
  have b:ContMDiffAt I I ∞ e.symm a:=(contMDiffOn_chart_symm (I:=I) (x:=x)).contMDiffAt (e.open_target.mem_nhds hit)
  have du:=b.mdifferentiableAt (by decide)
  have df:=f.mdifferentiableAt (by decide)
  have ie:Injective (mfderiv I I e.symm a):=by
    have eq:(e∘e.symm)=ᶠ[𝓝 a]id:=by filter_upwards [e.open_target.mem_nhds hit] with z hz;exact e.right_inv hz
    have der:=eq.mfderiv_eq (I:=I) (I':=I)
    rw [mfderiv_comp a (ex.symm ▸ df) du,mfderiv_id] at der
    intro u v uv
    have back(w:V):mfderiv I I e (e.symm a) (mfderiv I I e.symm a w)=w:=DFunLike.congr_fun der w
    exact (back u).symm.trans ((congrArg (mfderiv I I e (e.symm a)) uv).trans (back v))
  refine ⟨qs.contMDiffAt.comp a b,?_,?_⟩
  · intro v nv
    let w:=mfderiv I I e.symm a v
    have nw:w≠0:=fun z=>nv (ie (z.trans (map_zero _).symm))
    have c:=mfderiv_comp_apply a (qs.mdifferentiable (by decide) _) du v
    change 0<g (q (e.symm a)) (mfderiv I STModel (q∘e.symm) a v) _
    rw [c,ex]
    exact pos w nw
  · intro smooth rank
    let Φ:=fun z:ℝ×X=>(z.1,e z.2)
    have f0:ContMDiffAt K A ∞ Φ p:=(contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,f.comp (f:=Prod.snd) p contMDiffAt_snd⟩
    have t0:ContMDiffAt A RModel ∞ (Prod.fst:ℝ×V→ℝ) (0,a):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    have a0:ContMDiffAt A I ∞ (Prod.snd:ℝ×V→V) (0,a):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    have i0:ContMDiffAt A K ∞ i (0,a):=t0.prodMk (b.comp (0,a) a0)
    have ne:∀ᶠ w:ℝ×X in 𝓝 p,w.2∈e.source:=continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds own)
    have ef:(i∘Φ)=ᶠ[𝓝 p]id:=ne.mono (fun w hw=>Prod.ext rfl (e.left_inv hw))
    have d:=ef.mfderiv_eq (I:=K) (I':=K)
    rw [mfderiv_comp p (i0.mdifferentiableAt (by decide)) (f0.mdifferentiableAt (by decide)),mfderiv_id] at d
    have inj:Injective (mfderiv K A Φ p):=by
      intro u v uv
      have back(w:ℝ×V):mfderiv A K i (Φ p) (mfderiv K A Φ p w)=w:=DFunLike.congr_fun d w
      exact (back u).symm.trans ((congrArg (mfderiv A K i (Φ p)) uv).trans (back v))
    have germ:J=ᶠ[𝓝 p](J∘i)∘Φ:=ef.mono (fun w eq=>(congrArg J eq).symm)
    refine ⟨(smooth.comp p f0).congr_of_eventuallyEq germ,?_⟩
    rw [germ.mfderiv_eq,mfderiv_comp p (smooth.mdifferentiableAt (by decide)) (f0.mdifferentiableAt (by decide))]
    exact rank.comp inj
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_real_angular_chart_transports_material_central_rank_and_original_positive_screen_to_and_from_its_written_coordinates
