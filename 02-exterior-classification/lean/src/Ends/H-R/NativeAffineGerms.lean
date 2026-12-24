import C30RSeatEndsSmoothAffineCocycle
import C30RSeatEndsAffineUniqueness
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section

/-- The physical germ in the original receiving angular chart is an actual
joint germ of the measured affine cocycle. Each finite derivative order has
its own whole open neighborhood and the inverse scale stays positive there. -/
theorem the_real_smooth_nonzero_physical_receiving_chart_germs_of_an_affine_cocycle_give_submanifold_regularities_at_all_real_times
    {A X:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][TopologicalSpace X][ChartedSpace A X]
    [IsManifold 𝓘(ℝ,A) ∞ X][CompactSpace X](P:ℝ→X→X)
    (pc:∀t,ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (P t))
    (B:ℝ→X→ℝ×ℝ)(pos:∀s x,0<(B s x).2)
    (law:∀s t x,B (s+t) x=affinePairComposition (B s (P t x)) (B t x))
    (e:X→OpenPartialHomeomorph X A)(chart:∀x,chartAt A x=e x ∧ e x x=0)
    (germs:∀x,∃a:ℝ×A→ℝ×ℝ,ContDiffAt ℝ ∞ a 0 ∧
      ∀ᶠ w:ℝ×A in 𝓝 0,0<(a w).2 ∧ B w.1 ((e x).symm w.2)=reverseRead (a w)):
    ContMDiff (RModel.prod 𝓘(ℝ,A)) (RModel.prod RModel) ∞ (fun w:ℝ×X=>B w.1 w.2):=by
  apply physical_affine_cocycle_is_jointly_smooth_for_every_real_time_when_every_finite_order_is_verified_on_its_own_zero_time_angle_neighborhoods P pc B (fun s x=>(pos s x).ne') law
  intro n x
  let I:=𝓘(ℝ,A);let J:=RModel.prod I;let L:=RModel.prod RModel
  let U:=(e x).source
  have xo:x∈U:=by change x∈(e x).source;rw [←(chart x).1];exact mem_chart_source A x
  let G:=fun w:ℝ×X=>(w.1,e x w.2)
  have G0:G (0,x)=(0:ℝ×A):=Prod.ext rfl (chart x).2
  have source:∀ᶠ w:ℝ×X in 𝓝 ((0:ℝ),x),w.2∈U:=continuous_snd.continuousAt.preimage_mem_nhds ((e x).open_source.mem_nhds xo)
  have Gs(w:ℝ×X)(h:w.2∈U):ContMDiffAt J 𝓘(ℝ,ℝ×A) n G w:=by
    have ec:ContMDiffAt I I n (e x) w.2:=by
      rw [←(chart x).1]
      have hx:w.2∈(chartAt A x).source:=(chart x).1 ▸ h
      exact (contMDiffOn_chart (I:=I) (x:=x) w.2 hx).contMDiffAt ((chartAt A x).open_source.mem_nhds hx)
    exact (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,ec.comp w contMDiffAt_snd⟩
  have Gt:Tendsto G (𝓝 ((0:ℝ),x)) (𝓝 (0:ℝ×A)):=G0 ▸ (Gs (0,x) xo).continuousAt.tendsto
  obtain ⟨a,as',measured⟩:=germs x
  have asn:∀ᶠ w:ℝ×A in 𝓝 0,ContDiffAt ℝ n a w:=(as'.of_le (by simp : (n:WithTop ENat)≤∞)).eventually (by simp)
  let b:=fun w:ℝ×X=>B w.1 w.2
  have eq:b=ᶠ[𝓝 ((0:ℝ),x)] (fun w=>reverseRead (a (G w))):=by
    filter_upwards [source,Gt.eventually measured] with w ws h
    have inv:(e x).symm (e x w.2)=w.2:=(e x).left_inv ws
    have val:B w.1 ((e x).symm (e x w.2))=reverseRead (a (G w)):=h.2
    rw [inv] at val;exact val
  filter_upwards [source,Gt.eventually asn,Gt.eventually measured,eq.eventuallyEq_nhds] with w ws asmooth measuredHere localEq
  have as0:ContMDiffAt 𝓘(ℝ,ℝ×A) 𝓘(ℝ,ℝ×ℝ) n a (G w):=contMDiffAt_iff_contDiffAt.mpr asmooth
  have both:ContMDiffAt J 𝓘(ℝ,ℝ×ℝ) n (a∘G) w:=as0.comp w (Gs w ws)
  obtain ⟨ca₁,ca₂⟩:=(contMDiffAt_prod_module_iff _).mp both
  have smooth:ContMDiffAt J L n (fun v:ℝ×X=>reverseRead (a (G v))) w:=
    ((ca₁.neg).mul ca₂).prodMk (ca₂.inv₀ measuredHere.1.ne')
  exact smooth.congr_of_eventuallyEq localEq
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_real_smooth_nonzero_physical_receiving_chart_germs_of_an_affine_cocycle_give_submanifold_regularities_at_all_real_times
