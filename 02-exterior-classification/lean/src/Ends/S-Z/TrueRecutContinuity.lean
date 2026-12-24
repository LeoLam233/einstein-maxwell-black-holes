import C30RSeatEndsSamePositiveSectionHeight
open Set Filter Function Topology Metric
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
/-- A single true positive recut, known in original smooth angle germs at
the zero sheet, is continuous on one whole positive angular collar and
up to the actual old clock at radius zero. The member charts may have
different negative extensions; nowhere does their agreement on the
negative side enter. This supplies both the radial escape test of the
physical section and the per-radius angular homotopies used for branch count. -/
theorem genuine_smooth_positive_angular_recuts_on_a_compact_real_marked_level_give_one_uniform_continuous_open_collar_and_the_same_continuous_physical_boundary_values
    {C:Type*}[TopologicalSpace C][CompactSpace C][ChartedSpace (ℝ×ℝ) C]
    (h:ℝ×C→ℝ)(u:C→ℝ)(uc:Continuous u)(zero:∀y,h (0,y)=u y)
    (native:∀y:C,let e:=chartAt (ℝ×ℝ) y;∃b:ℝ×(ℝ×ℝ)→ℝ,b (0,e y)=u y ∧
      ContDiffAt ℝ ∞ b (0,e y) ∧ ∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→h z=b (z.1,e z.2)):
    (∀y:C,ContinuousWithinAt h (Ici (0:ℝ) ×ˢ (univ:Set C)) (0,y)) ∧
    ∃ε>0,(∀z:ℝ×C,0<z.1→z.1<ε→ContinuousAt h z) ∧
      ∀r∈Ioo (0:ℝ) ε,Continuous (fun y:C=>h (r,y)):=by
  classical
  let e:=fun y:C=>chartAt (ℝ×ℝ) y
  choose b base smooth same using native
  let W:=fun (y:C)(z:ℝ×C)=>(z.1,e y z.2)
  have cv(y:C)(z:ℝ×C)(mem:z.2∈(e y).source):ContinuousAt (W y) z:=
    continuousAt_fst.prodMk (((e y).continuousAt mem).comp continuousAt_snd)
  have center(y:C):y∈(e y).source:=mem_chart_source _ _
  have positive(y:C):∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→ContinuousAt h z:=by
    let O:=interior {z:ℝ×C|0<z.1→h z=b y (W y z)}
    have inside:((0:ℝ),y)∈O:=mem_interior_iff_mem_nhds.mpr (same y)
    have co:ContinuousAt (W y) ((0:ℝ),y):=cv y _ (center y)
    have cb:∀ᶠ v in 𝓝 (W y (0,y)),ContinuousAt (b y) v:=
      (((smooth y).of_le (m:=1) (by simp)).eventually (by simp)).mono (fun _ q=>q.continuousAt)
    have source:∀ᶠ z:ℝ×C in 𝓝 (0,y),z.2∈(e y).source:=
      continuousAt_snd.preimage_mem_nhds ((e y).open_source.mem_nhds (center y))
    filter_upwards [isOpen_interior.mem_nhds inside,source,co.tendsto.eventually cb] with z hz sz bz
    intro rp
    have localEq:h=ᶠ[𝓝 z]b y∘W y:=by
      filter_upwards [isOpen_interior.mem_nhds hz,continuousAt_fst.preimage_mem_nhds (Ioi_mem_nhds rp)] with w wo wp
      exact (interior_subset wo) wp
    exact (ContinuousAt.comp (g:=b y) (f:=W y) (x:=z) bz (cv y _ sz)).congr localEq.symm
  constructor
  · intro y
    let s:=Ici (0:ℝ)×ˢ (univ:Set C)
    show Tendsto h (𝓝[s] ((0:ℝ),y)) (𝓝 (h (0,y)))
    rw [zero]
    intro A hA
    have wb:ContinuousAt (b y∘W y) ((0:ℝ),y):=ContinuousAt.comp (g:=b y) (f:=W y) (x:=((0:ℝ),y)) (smooth y).continuousAt (cv y _ (center y))
    have w0:(b y∘W y) (0,y)=u y:=base y
    have in₁:∀ᶠ z:ℝ×C in 𝓝 (0,y),b y (W y z)∈A:=wb.preimage_mem_nhds (w0.symm ▸ hA)
    have in₂:∀ᶠ z:ℝ×C in 𝓝 (0,y),u z.2∈A:=(uc.comp continuous_snd).continuousAt.preimage_mem_nhds hA
    change ∀ᶠ z:ℝ×C in 𝓝[s] ((0:ℝ),y),h z∈A
    filter_upwards [in₁.filter_mono nhdsWithin_le_nhds,in₂.filter_mono nhdsWithin_le_nhds,(same y).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z bA uA hit hp
    change h z∈A
    have zpos:(0:ℝ)≤z.1:=hp.1
    rcases lt_or_eq_of_le zpos with pos|eq
    · rw [hit pos];exact bA
    · have z0:z=((0:ℝ),z.2):=Prod.ext eq.symm rfl
      exact (congrArg h z0).symm ▸ (zero z.2).symm ▸ uA
  · let G:Set (ℝ×C):={z|0<z.1→ContinuousAt h z}
    have all:({(0:ℝ)}:Set ℝ)×ˢ (univ:Set C)⊆interior G:=by
      rintro ⟨r,y⟩ ⟨eq,_⟩;obtain rfl:r=0:=eq;exact mem_interior_iff_mem_nhds.mpr (positive y)
    obtain ⟨U,V,uo,_,u0,vc,inc⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior all
    obtain ⟨ε,ep,fit⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (u0 (mem_singleton (0:ℝ))))
    have smoothP(z:ℝ×C)(rp:0<z.1)(small:z.1<ε):ContinuousAt h z:=by
      have r:z.1∈U:=fit (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos rp] using small)
      exact (show z∈G from interior_subset (inc ⟨r,vc (mem_univ z.2)⟩)) rp
    exact ⟨ε,ep,smoothP,fun r hr=>continuous_iff_continuousAt.mpr (fun y=>ContinuousAt.comp (f:=Prod.mk r) (g:=h) (x:=y) (smoothP (r,y) hr.1 hr.2) (continuousAt_const.prodMk continuousAt_id))⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.genuine_smooth_positive_angular_recuts_on_a_compact_real_marked_level_give_one_uniform_continuous_open_collar_and_the_same_continuous_physical_boundary_values
