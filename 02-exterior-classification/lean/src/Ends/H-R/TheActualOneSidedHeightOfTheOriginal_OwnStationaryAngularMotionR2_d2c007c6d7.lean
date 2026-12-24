import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,ℝ×ℝ)

/-- The extensions of the old graph in distinct true finite-face rooms need agree
only on the positive side. On a single common positive strip its old height is C¹,
and the derivative along the *actual moving angle* is one continuous, intrinsically
defined scalar. Thus neither of the two regularity hypotheses in the signed Stokes
test is an independent geometric input. No angle recut is assumed to be invertible. -/
theorem the_positive_ordinary_material_height_has_one_uniform_native_C1_strip_and_its_own_continuous_true_angular_orbit_derivative
    {C:Type*}[TopologicalSpace C][CompactSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold I₂ ∞ C]
    (h:ℝ×C→ℝ)(P:ℝ→C→C)(idP:∀y,P 0 y=y)
    (motion:ContMDiff (ModelWithCorners.prod I₁ I₂) I₂ ∞ (fun z:ℝ×C=>P z.1 z.2))
    (native:∀y:C,let e:=chartAt (ℝ×ℝ) y;∃b:ℝ×(ℝ×ℝ)→ℝ,
      ContDiffAt ℝ ∞ b (0,e y) ∧ ∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→h z=b (z.1,e z.2)):
    let v:=fun z:ℝ×C=>deriv (fun s:ℝ=>h (z.1,P s z.2)) 0
    ∃ε>0,let U:Set (ℝ×C):={z|z.1∈Ioo (0:ℝ) ε}
      (∀z∈U,ContMDiffAt (ModelWithCorners.prod I₁ I₂) I₁ 1 h z) ∧
      ContinuousOn h U ∧ ContinuousOn v U ∧
      ∀z∈U,HasDerivAt (fun s=>h (z.1,P s z.2)) (v z) 0:=by
  classical
  intro v
  let A:=ModelWithCorners.prod I₁ I₂
  let e:=fun y:C=>chartAt (ℝ×ℝ) y
  choose b smooth same using native
  let W:=fun (y:C)(z:ℝ×C)=>(z.1,e y z.2)
  have ws(y:C)(z:ℝ×C)(hz:z.2∈(e y).source):
      ContMDiffAt A 𝓘(ℝ,ℝ×(ℝ×ℝ)) 1 (W y) z:=by
    have sm:ContMDiffOn I₂ I₂ ∞ (e y) (e y).source:=contMDiffOn_chart
    have as:ContMDiffAt I₂ I₂ 1 (e y) z.2:=(sm.contMDiffAt ((e y).open_source.mem_nhds hz)).of_le (by simp)
    exact contMDiffAt_fst.prodMk_space (as.comp z contMDiffAt_snd)
  have nearby(y:C):∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→ContMDiffAt A I₁ 1 h z:=by
    let O:=interior {z:ℝ×C|0<z.1→h z=b y (W y z)}
    have hit:((0:ℝ),y)∈O:=mem_interior_iff_mem_nhds.mpr (same y)
    have ys:y∈(e y).source:=mem_chart_source _ _
    have wy:ContinuousAt (W y) ((0:ℝ),y):=(ws y _ ys).continuousAt
    have bh:∀ᶠ w in 𝓝 (W y (0,y)),ContDiffAt ℝ 1 (b y) w:=
      ((smooth y).of_le (m:=1) (by simp)).eventually (by simp)
    have es:∀ᶠ z:ℝ×C in 𝓝 (0,y),z.2∈(e y).source:=
      continuousAt_snd.preimage_mem_nhds ((e y).open_source.mem_nhds ys)
    filter_upwards [isOpen_interior.mem_nhds hit,es,wy.tendsto.eventually bh] with z hz sz bs
    intro pos
    have eq:h=ᶠ[𝓝 z] b y∘W y:=by
      filter_upwards [isOpen_interior.mem_nhds hz,continuousAt_fst.preimage_mem_nhds (Ioi_mem_nhds pos)] with a ao ap
      exact (interior_subset ao) ap
    have atb:ContMDiffAt 𝓘(ℝ,ℝ×(ℝ×ℝ)) I₁ 1 (b y) (W y z):=contMDiffAt_iff_contDiffAt.mpr bs
    exact (atb.comp z (ws y z sz)).congr_of_eventuallyEq eq
  let L:Set (ℝ×C):={z|0<z.1→ContMDiffAt A I₁ 1 h z}
  have all:({(0:ℝ)}:Set ℝ)×ˢ(univ:Set C)⊆interior L:=by
    rintro ⟨r,y⟩ ⟨eq,_⟩
    obtain rfl:r=0:=eq
    exact mem_interior_iff_mem_nhds.mpr (nearby y)
  obtain ⟨U,V,uo,_,u0,vc,inc⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior all
  obtain ⟨ε,ep,fit⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (u0 (mem_singleton (0:ℝ))))
  let slab:Set (ℝ×C):={z|z.1∈Ioo (0:ℝ) ε}
  have hs(z:ℝ×C)(hz:z∈slab):ContMDiffAt A I₁ 1 h z:=by
    have zp:0<z.1:=hz.1
    have rz:z.1∈U:=fit (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos zp] using hz.2)
    exact (show z∈L from interior_subset (inc ⟨rz,vc (mem_univ z.2)⟩)) zp
  let f:=fun (z:ℝ×C)(t:ℝ)=>h (z.1,P t z.2)
  have hf(z:ℝ×C)(hz:z∈slab):ContMDiffAt (A.prod I₁) I₁ 1 (Function.uncurry f) (z,0):=by
    let m:=fun w:(ℝ×C)×ℝ=>(w.1.1,P w.2 w.1.2)
    have θ:ContMDiffAt (A.prod I₁) (ModelWithCorners.prod I₁ I₂) 1 (fun w:(ℝ×C)×ℝ=>(w.2,w.1.2)) (z,0):=
      contMDiffAt_snd.prodMk (contMDiffAt_snd.comp (z,(0:ℝ)) contMDiffAt_fst)
    have mt:ContMDiffAt (A.prod I₁) A 1 m (z,0):=
      (contMDiffAt_fst.comp (z,(0:ℝ)) contMDiffAt_fst).prodMk
       (((motion.contMDiffAt (x:=((0:ℝ),z.2))).of_le (m:=1) (by simp)).comp (z,(0:ℝ)) θ)
    have at0:m (z,0)=z:=Prod.ext rfl (idP _)
    have sh:ContMDiffAt A I₁ 1 h (m (z,0)):=at0.symm ▸ hs z hz
    exact sh.comp (z,(0:ℝ)) mt
  have vc'(z:ℝ×C)(hz:z∈slab):ContinuousAt v z:=by
    have hg:ContMDiffAt A I₁ 0 (fun _:ℝ×C=>(0:ℝ)) z:=contMDiffAt_const
    have hi:ContMDiffAt A A 0 (id:ℝ×C→ℝ×C) z:=contMDiffAt_id
    have ho:ContMDiffAt A I₁ 0 (fun _:ℝ×C=>(1:ℝ)) z:=contMDiffAt_const
    have sm:=ContMDiffAt.mfderiv_apply (x₀:=z) f (fun _=>(0:ℝ)) id (fun _=>(1:ℝ))
      (hf z hz) hg hi ho (by simp)
    simpa only [inTangentCoordinates_model_space,id_eq,mfderiv_eq_fderiv,fderiv_apply_one_eq_deriv,v,f] using sm.continuousAt
  refine ⟨ε,ep,hs,fun z hz=>(hs z hz).continuousAt.continuousWithinAt,
    fun z hz=>(vc' z hz).continuousWithinAt,?_⟩
  intro z hz
  have line:ContMDiffAt I₁ (A.prod I₁) 1 (fun t:ℝ=>(z,t)) 0:=contMDiffAt_const.prodMk contMDiffAt_id
  have atz:ContMDiffAt I₁ I₁ 1 (f z) 0:=(hf z hz).comp 0 line
  exact ((contMDiffAt_iff_contDiffAt.mp atz).differentiableAt (by decide)).hasDerivAt
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_positive_ordinary_material_height_has_one_uniform_native_C1_strip_and_its_own_continuous_true_angular_orbit_derivative
