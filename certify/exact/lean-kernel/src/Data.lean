/- The stretches of s and how the surface is cut up for each of them. These are all the data of the check. -/
import Program
namespace Cert
/-- which derivative; centre and half width in units of 2^-20 -/
def stretches : List Jb := [
  ⟨2, 32768, 32768⟩,
  ⟨0, 93268, 27732⟩,
  ⟨0, 156000, 35000⟩,
  ⟨0, 241000, 50000⟩,
  ⟨0, 348500, 57500⟩,
  ⟨0, 461000, 55000⟩,
  ⟨0, 561000, 45000⟩,
  ⟨0, 651000, 45000⟩,
  ⟨0, 741000, 45000⟩,
  ⟨0, 848500, 62500⟩,
  ⟨0, 979788, 68788⟩,
  ⟨1, 55000, 55000⟩,
  ⟨1, 145000, 35000⟩,
  ⟨1, 207500, 27500⟩,
  ⟨1, 260000, 25000⟩,
  ⟨1, 305000, 20000⟩,
  ⟨1, 352500, 27500⟩,
  ⟨1, 412500, 32500⟩,
  ⟨1, 475000, 30000⟩,
  ⟨1, 540000, 35000⟩,
  ⟨1, 610000, 35000⟩,
  ⟨1, 680000, 35000⟩,
  ⟨1, 752500, 37500⟩,
  ⟨1, 830000, 40000⟩,
  ⟨1, 912500, 42500⟩,
  ⟨1, 1001788, 46788⟩]
/-- how the four pieces of the half sphere are cut up, for all stretches at once. At each patch, one letter for every stretch that needs it, in order: l = used as it is, x/y = halved in x/y;
    a number after a letter says how many stretches in a row have it, no number means all the rest. Then the two halves follow, first for the x-stretches, then for the y-stretches. -/
def cuts : List String := [
  "xyyy11x4yll3yllx11l1x3y2xy5llx2llly7ll1x1lllx3lllllxy11l10yx3lllx4llly11l4yx4lllx6ll1y1llll1y1lllxyy11l3yx7ll1y1llly3lllx11l6xy3llly4llly11l1yx11l1xy5llly5lllxy5l7y2llly5lllyy11l2x1yllx11l9xy3llll1y2lllx12l1xy4llll1y2lllx11l2xyy4llll1y3llly11l1yl1y2l10y2llll1y2lllyyxy11l1yx11l1xy6l6y1llly4lllx11l9xy4llll1y2llly11l3yx11l7xl1y2llll1y1lllx6ll1y1llllx11l3xy11l6yx7ll1y1llll1y1lllx4llly1x1y5lyllylllly11l4yx11l7xy6lx2lllly3lllx6l9x2ly3llly2lllyyy11x2yllx11l3xy11l3yl1x1lllx3llly11l5yl1x1lllx3lllxy11l3yx6lllx8l12xl1y1llll1y1llly11l4x1y1x2yllx4lllx6l10xllyx11l1xx11l2x1y1x5y1xyl1y1llll1y1llly11l1y2l3yl1y1llll1y1llllxllx6y5l4x5yy7llly4lllllx11l3xyx11l1xl1y1llllx7l13xl1y1lllly11l3y1l1yl1x3l8x1llll1x1lllyy11l2yx11l2xy11l8yl1x3llll1x1llly8ll1x1llllx11l3x9ly5llly2llly11l5yx5l6x8ly2llllx3l9x7lll5y1lll",
  "xyxyy11l4yx11l8xl1y2llll1y3lllx9y2l4x4yy6lll1x1llly9lll1x1llllxllyx11l3xy11l7yl1x2llll1x3llly11l6yl1x2lllx4lllx11l2xx5y6l6yyllylllly11l6yx6lllx5lllyy11l1yx11l9xy4llly5lllx11l5xy1x1y9l6yyllylllly1x1y9l7yyllyllllyx11l4xy11l5yl1x3lllx5llly11l7yl1x2lllx4l1x6lllx11l6xy11l5yx6lllx4llly1x1y2x7l8xy3llly1l3y1lllxlllyxyx11l4xy11l4yx6lllx4llly11l8yx4llll1x2lllx11l8xy11l4yl1x2llll1x1llly11l6yl1x1lllly11l6yx11l4xy1x1y6lyllylllly7ll1x1llllx11l7xl1y2l3y5llll1y1l7y1lllx11l3xy11l5yx10y1l4x2yy4l4y2l1ylll1y1l7y1lllxlllx6l3x2l6xl1y1lllly11l6yx11l5xllx2lllyyx11y2xyx11l8xy4llly4lllx11l7xy1x1y6l1y1lyllylllly6l2y3llly11l5yx8l1x2l5xy2llll1y1lllx11l6xy4l4y3llll1y1l7y2lllllx11y4xyx11l5xy11l4yl1x1l6x3llll1x1l2x7llly11ll1x1l6xlll1x1l3x2y2x1yllllx11l8xy1x1y2x6y1ly1l1y4lllylll2xllly11ll1x1l2x6lll4y1llll4x5llly11l5yx11l4xy11ll9y1llll7y3llll1y1l3y6lllx11ly2l1y7ll4y4llll4y3llll1y1l3y5ll3y1llll1y3lllllyx11l6xx11l5yyy3l1y1x2y1llllllyy2l2y2x1y2llylll3x2lllllllx11l8xy10ll1y1l2y4ll2ylll2y1lllly9ll4y4ll1y2lllllx11l5xy2x2y7l8yllx9lllly11lx2l1x4llll",
  "xxyyy12l1yx11l7xy11l1ylly6l4y1l5yllx11l5xy11l2yl1x1l15xlll1x1l5x4l2xlly11l7yllx11l1y5xyy1x1y9xy1llly1lllllx1y2x3l6x5y1llllly13xyllylly11llly3lllllyy11l1yx11l4xy1x2y2l7x6y1llllll1x1l11xl2y3llll2y6lllx8l1x2l4xy2l9x4llllll1x1l10x7lll2y2llly12l2yx5l10xy2l4y1x1y3lyllllll7x5lllx4l12xl1y1l2ylll5y6lllyyy11l3yx10ly3llllx11l7xy4llly2l3y1llly11l5yx11l4xy5l8y3llly2l1y2lllx11l5xy2l8y1l1ylly2l7y2l4yllyy11l5yx11l3xl9y2l1yl3xlll2xlll9y2l3yl1x1l2xlll2xllx4l1x6l2xl11xy4llll1y5llll9y1l2yl2xl1x2llll2x2llll1xl1x2llll2x2llly11l6yx2l8x1l1xl4x6llll5xy3llll1y3lx2lllly2l11xx1l1x2llll1x2lllllyyx11y11xyx5lllx4y2x4llllxlly11l3yy1lllx2l1x3lllllx12l4xy11l6yx10ly2l1y2llll3y2lllx11llly11lx2y3x1llllly2l2y4lllyx12l4xy11l4yx5y3x3l4xl5y3l1yll2xlll5y3lll1xllllx2l4x5l2xl5y2l1yl1x1l1xlll2xl1x2llll2x1llll5y2l3yx2lllxlly11l7yl1y1l2y7ll3y2llll4y3llll1y1l4y3x2l3yyllyllllx11y8xyl1x1l7x2l1xl4yl1xx2lllll1x2llll2y1l3yl2xllll1x1l10xl2x2lllly11l2yl1y1l8y1l3yl1x1lllllll",
  "xyyyx11l3xx4l10x1y1x6yl5ylll5ylllly3l13yl4x5llll4x4lllx11l2xx6l4x1l4xy2l7y3llly2l8y1llly4l6y1l6ylx1lllxx11l2x1y2xy11l2x1yllx2lllxll15ylly11l3yy2llly2x9l2xl8x1l4xllllllly11l5yx11l6xy2llllx11l8xllxyx11l2y3xx11y1xyllyl8y3l2y3x1ylylll6xllllllyx11l3xl5y6l1yl4x2l2xlll2xlll7y4l3yll2x2l2xlll1x1l1x8l3xl3yl4x2l1xllll3y3x3l1y2xyl1y2l1ylllylllllly12l2yx11l4xx2l6x3l2xlll1x1l3x6l3xllx11l6xl1y1l6y3l1ylllyy11l5yx11l7xl9ylllx11l4xl5y4x2l1y2xylll1y1lllll2x2lllly11l4yx11l5xl6y5l2yl2x3l1xllllx11l8xllyyyx11l7xy3l10ylly3l11yllx11l8xy4llly3llly12l1yx11l8xy3llly2lllx11l9xy2llllyx12l4xy11l4ylly11l8yllyx11l13xy2llllx11l14xy2llll"]
end Cert
