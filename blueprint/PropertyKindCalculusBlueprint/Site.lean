import VersoBlueprint.Site
import PropertyKindCalculusBlueprint.Blueprint

open Verso Doc
open Verso.Genre Manual

/-- The site `lake exe vbp build` renders: the multi-page blueprint and its one-page form. -/
def PropertyKindCalculusBlueprint.site : Informal.SiteBuild := fun capture args =>
  Informal.buildSite capture (%doc PropertyKindCalculusBlueprint.Blueprint) args
    (config := { emitHtmlSingle := .immediately })
