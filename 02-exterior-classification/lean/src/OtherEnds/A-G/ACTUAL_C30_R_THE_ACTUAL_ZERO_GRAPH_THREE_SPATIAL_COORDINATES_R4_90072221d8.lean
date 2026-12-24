import DOC_ACTUAL_FLOWBOX_FIXED_SLICE_CHART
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

/-- A written height equality for the actual subset, even only as a germ, produces
a true open chart of the subset with its subspace topology. Its domain is open in
the actual subset, its target is open in the three spatial parameters, and both
formulas hold on those domains. No differentiability of an orbit projection occurs. -/
theorem originalSection_a_true_local_graph_equality_constructs_a_real_open_chart_of_the_section_with_its_genuine_ambient_readers
    {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y](G:Set X)(p:G)
    (F:OpenPartialHomeomorph X (ℝ×Y))(ps:p.val∈F.source)(h:Y→ℝ)(D:Set Y)
    (do':IsOpen D)(pd:(F p.val).2∈D)(hc:ContinuousOn h D)
    (same:∀ᶠ x in 𝓝 p.val,x∈G↔(F x).1=h (F x).2):
    ∃A:OpenPartialHomeomorph G Y,p∈A.source∧(∀u:G,A u=(F u.val).2)∧
      (∀u∈A.source,u.val∈F.source)∧
      ∀y∈A.target,y∈D ∧ (h y,y)∈F.target ∧ (A.symm y).val=F.symm (h y,y):=by
  classical
  obtain ⟨L,lg,lo,pl⟩:=mem_nhds_iff.mp same
  let e:=fun y:Y=>(h y,y)
  let T:=F.target∩F.symm ⁻¹' L
  have to':IsOpen T:=F.symm.continuousOn.isOpen_inter_preimage F.open_target lo
  let R:=D∩e ⁻¹' T
  have ec:ContinuousOn e D:=hc.prodMk continuousOn_id
  have ro:IsOpen R:=ec.isOpen_inter_preimage do' to'
  let W:Set G:=Subtype.val ⁻¹' (F.source∩L)
  have wo:IsOpen W:=(F.open_source.inter lo).preimage continuous_subtype_val
  let read:=fun x:G=>(F x.val).2
  have fc:ContinuousOn (fun x:G=>F x.val) W:=F.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx=>hx.1)
  have rc:ContinuousOn read W:=continuous_snd.comp_continuousOn fc
  let U:=W∩read ⁻¹' R
  have uo:IsOpen U:=rc.isOpen_inter_preimage wo ro
  have graph(x:G)(xl:x.val∈L):e (read x)=F x.val:=Prod.ext ((lg xl).mp x.property).symm rfl
  have pin:p∈U:=by
    refine ⟨⟨ps,pl⟩,pd,?_,?_⟩
    · rw [graph p pl];exact F.map_source ps
    · change F.symm (e (read p))∈L
      rwa [graph p pl,F.left_inv ps]
  have mem(y:Y)(hy:y∈R):F.symm (e y)∈G:=by
    apply (lg hy.2.2).mpr
    rw [F.right_inv hy.2.1]
  let back:=fun y:Y=>if hy:y∈R then (⟨F.symm (e y),mem y hy⟩:G) else p
  have bw(y:Y)(hy:y∈R):(back y).val=F.symm (e y):=by
    dsimp only [back]
    rw [dite_eq_left hy]
  have inv(y:Y)(hy:y∈R):read (back y)=y:=by
    change (F (back y).val).2=y
    rw [bw y hy,F.right_inv hy.2.1]
  have bf:ContinuousOn back R:=by
    have b0:ContinuousOn (fun y=>(back y).val) R:=
      (F.symm.continuousOn.comp (ec.mono inter_subset_left) (fun _ hR=>hR.2.1)).congr (fun y hy=>bw y hy)
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuousOn_iff_continuous_domRestrict.mp b0).subtype_mk (fun y=>(back y.val).property)
  let A:OpenPartialHomeomorph G Y:={
    toPartialEquiv:={
      toFun:=read,invFun:=back,source:=U,target:=R,map_source':=fun _ h=>h.2,
      map_target':=by
        intro y hy
        refine ⟨⟨?_,?_⟩,?_⟩
        · rw [bw y hy];exact F.map_target hy.2.1
        · rw [bw y hy];exact hy.2.2
        · change read (back y)∈R
          rwa [inv y hy]
      left_inv':=by
        intro x hx
        apply Subtype.ext
        rw [bw _ hx.2,graph x hx.1.2,F.left_inv hx.1.1]
      right_inv':=inv}
    open_source:=uo,open_target:=ro,continuousOn_toFun:=rc.mono inter_subset_left,continuousOn_invFun:=bf}
  exact ⟨A,pin,fun _=>rfl,fun _ h=>h.1.1,fun y hy=>⟨hy.1,hy.2.1,bw y hy⟩⟩
end
end EMClassification
#print axioms EMClassification.originalSection_a_true_local_graph_equality_constructs_a_real_open_chart_of_the_section_with_its_genuine_ambient_readers
