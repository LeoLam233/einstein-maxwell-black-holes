import C30RSeatEndsReferenceAnnuli
open Set Filter Function Metric Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section

private theorem true_zero_slice_tube {E X:Type*} [NormedAddCommGroup E] [TopologicalSpace X] [CompactSpace X]
    (D:Set (E×X))(loc:∀x:X,D∈𝓝 ((0:E),x)):
    ∃δ>0,∀u:E,‖u‖<δ→∀x:X,(u,x)∈D:=by
  have whole:({0}:Set E)×ˢ (univ:Set X)⊆interior D:=by
    rintro ⟨u,x⟩ ⟨h,_⟩;obtain rfl:u=0:=h;exact mem_interior_iff_mem_nhds.mpr (loc x)
  obtain ⟨U,V,uo,_,uz,vx,inc⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior whole
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (uz (mem_singleton (0:E))))
  exact ⟨δ,dp,fun u hu x=>interior_subset (inc ⟨ball (by simpa only [Metric.mem_ball,dist_zero_right] using hu),vx (mem_univ _)⟩)⟩

/-- Compactness and actual local crossing laws give a *single* physical
height on a positive open collar. None of the negative-radius extensions
of different charts need agree. Nor does the proof assume a single,
globally supplied amplitude around the old height, or the injectivity of
the angular projection of the recut. -/
theorem all_original_local_clock_crossings_on_the_selected_positive_side_of_a_compact_marked_level_glue_to_one_actual_height_on_a_uniform_collar
    {X:Type*}[TopologicalSpace X][CompactSpace X](u:X→ℝ)(uc:Continuous u)
    (S:ℝ×X→ℝ→Prop)(h:X→ℝ×X→ℝ)(h0:∀y,h y (0,y)=u y)
    (cc:∀y,ContinuousAt (h y) (0,y))
    (graph:∀y,∀ᶠ w:(ℝ×X)×ℝ in 𝓝 ((0,y),u y),0<w.1.1→(S w.1 w.2 ↔ w.2=h y w.1)):
    ∃ε>0,∃η>0,∃g:ℝ×X→ℝ,(∀y,g (0,y)=u y) ∧
      (∀z:ℝ×X,0<z.1→z.1<ε→
        |g z-u z.2|<η ∧ S z (g z) ∧ ∀t,|t-u z.2|<η→(S z t ↔ t=g z)) ∧
      ∀y,∀ᶠ z:ℝ×X in 𝓝 (0,y),0<z.1→g z=h y z:=by
  classical
  let D:Set ((ℝ×ℝ×ℝ)×X):={w|0<w.1.1→S (w.1.1,w.2) (u w.2+w.1.2.1)→S (w.1.1,w.2) (u w.2+w.1.2.2)→w.1.2.1=w.1.2.2}
  have loc(y:X):D∈𝓝 ((0:ℝ×ℝ×ℝ),y):=by
    let a:=fun w:(ℝ×ℝ×ℝ)×X=>((w.1.1,w.2),u w.2+w.1.2.1)
    let b:=fun w:(ℝ×ℝ×ℝ)×X=>((w.1.1,w.2),u w.2+w.1.2.2)
    have ac:Continuous a:=by dsimp only [a];fun_prop
    have bc:Continuous b:=by dsimp only [b];fun_prop
    have az:a ((0:ℝ×ℝ×ℝ),y)=((0,y),u y):=Prod.ext rfl (add_zero _)
    have bz:b ((0:ℝ×ℝ×ℝ),y)=((0,y),u y):=Prod.ext rfl (add_zero _)
    have aa:Tendsto a (𝓝 ((0:ℝ×ℝ×ℝ),y)) (𝓝 ((0,y),u y)):=az ▸ ac.continuousAt.tendsto
    have bb:Tendsto b (𝓝 ((0:ℝ×ℝ×ℝ),y)) (𝓝 ((0,y),u y)):=bz ▸ bc.continuousAt.tendsto
    filter_upwards [aa.eventually (graph y),bb.eventually (graph y)] with w ga gb
    intro rp root₁ root₂
    exact add_left_cancel (((ga rp).mp root₁).trans ((gb rp).mp root₂).symm)
  obtain ⟨η,ep,unique⟩:=true_zero_slice_tube D loc
  have one (z:ℝ×X)(p:0<z.1)(small:z.1<η)(a b:ℝ)(ha:|a-u z.2|<η)(hb:|b-u z.2|<η)
      (ar:S z a)(br:S z b):a=b:=by
    let w:ℝ×ℝ×ℝ:=(z.1,a-u z.2,b-u z.2)
    have n:‖w‖<η:=by
      change max ‖z.1‖ (max ‖a-u z.2‖ ‖b-u z.2‖)<η
      simpa only [Real.norm_eq_abs,abs_of_pos p,max_lt_iff] using And.intro small (And.intro ha hb)
    have test:=unique w n z.2
    change 0<z.1→S z (u z.2+(a-u z.2))→S z (u z.2+(b-u z.2))→a-u z.2=b-u z.2 at test
    rw [add_sub_cancel,add_sub_cancel] at test
    exact sub_left_inj.mp (test p ar br)
  have near(y:X):∀ᶠ z:ℝ×X in 𝓝 (0,y),|h y z-u z.2|<η ∧ (0<z.1→S z (h y z)):=by
    have start:ContinuousAt (fun z:ℝ×X=>u z.2) (0,y):=(uc.comp continuous_snd).continuousAt
    have diff:ContinuousAt (fun z:ℝ×X=>|h y z-u z.2|) (0,y):=((cc y).sub start).abs
    have hit:|h y (0,y)-u y|<η:=by rw [h0,sub_self,abs_zero];exact ep
    have sm:∀ᶠ z:ℝ×X in 𝓝 (0,y),|h y z-u z.2|<η:=diff.eventually (Iio_mem_nhds hit)
    have pair:ContinuousAt (fun z:ℝ×X=>(z,h y z)) (0,y):=continuousAt_id.prodMk (cc y)
    have map:Tendsto (fun z:ℝ×X=>(z,h y z)) (𝓝 (0,y)) (𝓝 ((0,y),u y)):=by simpa only [h0] using pair.tendsto
    filter_upwards [sm,map.eventually (graph y)] with z sz gz
    exact ⟨sz,fun p=>(gz p).mpr rfl⟩
  let existsRoot:=fun z:ℝ×X=>∃t,|t-u z.2|<η ∧ S z t
  let good:Set (ℝ×X):={z|0<z.1→existsRoot z}
  have adj(y:X):good∈𝓝 ((0:ℝ),y):=(near y).mono (fun z hz p=>⟨h y z,hz.1,hz.2 p⟩)
  obtain ⟨δ,dp,all⟩:=true_zero_slice_tube good adj
  let ε:=min δ η
  have εp:0<ε:=lt_min dp ep
  let g:=fun z:ℝ×X=>if hz:0<z.1 ∧ existsRoot z then hz.2.choose else u z.2
  have own(z:ℝ×X)(p:0<z.1)(q:z.1<ε):|g z-u z.2|<η ∧ S z (g z):=by
    have nr:‖z.1‖<δ:=by rw [Real.norm_eq_abs,abs_of_pos p];exact q.trans_le (min_le_left _ _)
    have r:0<z.1 ∧ existsRoot z:=⟨p,all z.1 nr z.2 p⟩
    simpa only [g,dif_pos r] using r.2.choose_spec
  refine ⟨ε,εp,η,ep,g,?_,?_,?_⟩
  · intro y;exact dif_neg (fun bad=>(lt_irrefl (0:ℝ)) bad.1)
  · intro z p q;obtain ⟨small,root⟩:=own z p q
    exact ⟨small,root,fun t ht=>⟨fun st=>one z p (q.trans_le (min_le_right _ _)) t (g z) ht small st root,fun h=>h ▸ root⟩⟩
  · intro y
    have upper:∀ᶠ z:ℝ×X in 𝓝 ((0:ℝ),y),z.1<ε:=(continuous_fst.continuousAt (x:=((0:ℝ),y))).eventually (Iio_mem_nhds εp)
    filter_upwards [near y,upper] with z loc q
    intro p
    obtain ⟨sm,root⟩:=own z p q
    exact one z p (q.trans_le (min_le_right _ _)) _ _ sm loc.1 root (loc.2 p)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_original_local_clock_crossings_on_the_selected_positive_side_of_a_compact_marked_level_glue_to_one_actual_height_on_a_uniform_collar
