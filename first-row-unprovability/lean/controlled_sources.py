"""Choose bounded geometry and fresh-name witnesses in five pinned compiler modules.

The replacements apply to the build copy. Each requires a unique source match.
"""

from pathlib import Path


def once(code: str, old: str, new: str) -> str:
    if code.count(old) != 1:
        raise ValueError(f"Expected exactly one occurrence of {old[:90]!r}")
    return code.replace(old, new)


def refine_source(root: Path, module: str, code: str) -> str:
    short = module.rsplit(".", 1)[-1]
    if short in {"IntrinsicCallReserve", "IntrinsicUnpackGeometry"}:
        reserve = short == "IntrinsicCallReserve"
        checked = (root / "AllocationBounds.lean").read_text(encoding="utf-8")
        name = "bounded_reserve" if reserve else "bounded_unpack"
        end = "/-- A packed token" if reserve else "#print axioms bounded_reserve"
        lemma = checked[checked.index("theorem " + name):checked.index(end)].strip()
        lemma = lemma.replace("reservePivot" if reserve else "unpackPivot", "atPivot")
        code = once(code, "namespace Item1", "import RouteBounds\n\nnamespace Item1")
        code = once(code, "open Item1IntrinsicExpose (Route)", "open Item1IntrinsicExpose (Route)\nopen LaverZ2.RouteBounds")
        code = once(code, "noncomputable def fromEdge", lemma + "\n\nnoncomputable def fromEdge")
        choice = "Classical.choice (fromRoute "
        code = once(code, choice, "Classical.choose (" + name + " ")
        signature = code[code.index("noncomputable def fromEdge"):code.index(" :=\n  Classical.choose (" + name)]
        result = "Reserves w r b grade count" if reserve else "Opened w row marker token grade"
        geometry = ("Geometry (grade+count+2) w (fromEdge wf w edge grade count).world" if reserve else
                    "Geometry (grade+1+2) w (fromEdge wf w live registered before grade).world")
        lemma_signature = once(once(signature, "noncomputable def fromEdge", "theorem fromEdge_geometry"), result, geometry)
        body = code.split(" :=\n  Classical.choose (" + name, 1)[1].split("\n\nend Item1", 1)[0]
        lemma_body = " :=\n  Classical.choose_spec (" + name + body
        return once(code, "\nend Item1", "\n" + lemma_signature + lemma_body + "\n\nend Item1")

    if short == "IntrinsicStoredAllocation":
        code = once(code, "namespace Item1", "import MinimumNat\n\nnamespace Item1")
        code = once(code, "Classical.choose (earlierBound", "LaverZ2.MinimumNat.least (earlierBound")
        code = once(code, "bound.choose_spec _", "(LaverZ2.MinimumNat.least_spec bound).1 _")
        code = once(code, "max trace.limit bound.choose + 1", "max trace.limit (LaverZ2.MinimumNat.least bound) + 1")
        width_lemma = '''
theorem sourceWidth_le {F} (trace : Prefix source table) (η : YesMetaZFC.Logic.FirstOrder.Env I [] F)
    (reserved : List (I.Carrier Item1IntrinsicQuantified.S)) (b : Nat)
    (h : ∀ X ∈ Item1IntrinsicMarkerParameters.parameters η ++ reserved,
      ∀ j, X = source.name (j+1) → j < b) : sourceWidth trace η reserved ≤ max trace.limit b + 1 := by
  unfold sourceWidth
  let e := earlierBound source (Item1IntrinsicMarkerParameters.parameters η ++ reserved)
  have small := (LaverZ2.MinimumNat.least_spec e).2 b h
  change max trace.limit (LaverZ2.MinimumNat.least e) + 1 ≤ max trace.limit b + 1
  omega
'''
        return once(code, "\nend Item1", width_lemma + "\nend Item1")

    if short in {"IntrinsicLinkedExecution", "IntrinsicReceiptHistory"}:
        code = once(code, "namespace Item1", "import FreshFloor\n\nnamespace Item1")
        return once(code, "⟨known.1.choose,known.1.choose_spec⟩",
                    "(LaverZ2.CompilerBounds.optimalSource src known.1)")

    return code
